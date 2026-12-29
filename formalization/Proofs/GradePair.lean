module

public import Statement
public import Proofs.GradeCarry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact leading and complementary equations in the central dilation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}

def scaledGen (G : Graded n g q) (k : ℕ) (S : Scale q) (x r : ℝ) :=
  (1/S.α) • (liftOp n (G.weights S.α).inverse * (G.gen k S x - r • 1) * G.centralD S.α)

def moveTo (T : ℝ → Op g) (Z : ℝ → Vec n) (t : ℝ) := liftOp n (T t).inverse (Z t)

def high (g : ℕ) (Z : ℝ → Vec n) (t : ℝ) := fstC g n (Z t)
def low (g : ℕ) (Z : ℝ → Vec n) (t : ℝ) := sndC g n (Z t)

def residueAt (G : Graded n g q) (k : ℕ) (S : Scale q) (T : ℝ → Op g)
    (Z : ℝ → Vec n) (t : ℝ) :=
  G.defect k S (T t) (S.x G.c t) (Z t)

def topError (G : Graded n g q) (k : ℕ) (S : Scale q) (T : ℝ → Op g)
    (Z : ℝ → Vec n) (t : ℝ) :=
  (1/S.α) • fstC g n (G.residueAt k S T Z t)

def bottomError (G : Graded n g q) (k : ℕ) (S : Scale q) (T : ℝ → Op g)
    (Z : ℝ → Vec n) (t : ℝ) :=
  sndC g n (G.residueAt k S T Z t)

theorem Physical.gen_parts (hp : G.Physical k a b S) (hg : g ≤ n)
    (hx : x ∈ Icc a b) (r : ℝ) (z : Vec n) :
    fstC g n ((G.gen k S x - r • 1) z) =
      (G.star (gradeOrder k) S.ξ S.e x - r • 1) (fstC g n z) +
        fstC g n (G.remainder (gradeOrder k) (S.ξ,S.e,x) z) ∧
    sndC g n ((G.gen k S x - r • 1) z) =
      G.lowerAt k S r x (sndC g n z) +
        sndC g n (G.remainder (gradeOrder k) (S.ξ,S.e,x) z) := by
  have hb := fullPoly_block (G := G) hp.valid hx S.e
  rw [gen_eq,remainder]
  simp only [sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,lowerAt,
    fst_block hg hb,snd_block hg hb,fullPoly_group,lower,reduced]
  constructor <;> abel

theorem Physical.read_scaled (hp : G.Physical k a b S) (hg : g ≤ n)
    (hx : x ∈ Icc a b) (r : ℝ) (z : Vec n) :
    fstC g n (G.scaledGen k S x r z) =
      (1/S.α) • ((G.weights S.α).inverse *
        (G.star (gradeOrder k) S.ξ S.e x - r • 1) * G.weights S.α) (fstC g n z) +
      (1/S.α) • fstC g n (G.defect k S (G.weights S.α) x z) ∧
    sndC g n (G.scaledGen k S x r z) =
      (1/S.α) • (G.lowerAt k S r x (sndC g n z) +
        sndC g n (G.defect k S (G.weights S.α) x z)) := by
  have hh := hp.gen_parts hg hx r (liftOp n (G.weights S.α) z)
  rw [show fstC g n (liftOp n (G.weights S.α) z) = _ from fst_lift hg _ _,
    snd_lift hg] at hh
  rw [scaledGen,show G.centralD S.α = liftOp n (G.weights S.α) from rfl,defect]
  simp only [smul_apply,mul_apply_eq_comp,map_smul,fst_lift hg,snd_lift hg,hh.1,hh.2,
    map_add,smul_add]
  exact ⟨trivial,trivial⟩

theorem scaled_star (G : Graded n g q) (k : ℕ) (ha : 0 < S.α) (t r : ℝ) (y : Vec g) :
    (1/S.α) • ((G.weights S.α).inverse *
        (G.star (gradeOrder k) S.ξ S.e (S.x G.c t) - (G.lc+S.α*r) • 1) *
          G.weights S.α) y = G.F (gradeOrder k) S S.e t y - r • y := by
  rw [F,op_add_smul,← sub_sub,mul_sub,sub_mul,op_mul_smul,op_smul_mul,mul_one,
    (G.weights_valid ha).2,sub_apply,smul_apply,one_apply_eq_self,smul_apply,smul_sub,
    smul_smul,one_div,inv_mul_cancel_left₀ ha.ne']


def Runs (G : Graded n g q) (k : ℕ) (S : Scale q) (f : ℝ → ℝ) (u v : ℝ) (Z : ℝ → Vec n) :=
  ∀ t ∈ Icc u v, HasDerivWithinAt Z ((1/S.η) •
    G.scaledGen k S (S.x G.c t) (f (S.x G.c t)) (Z t)) (Icc u v) t

theorem Path.scale (hy : G.Path k S f u v Y₀) (hg : g ≤ n) (ha : 0 < S.α) :
    G.Runs k S f u v (moveTo (G.mid S) Y₀) := by
  intro t ht
  let D := liftOp n (G.weights S.α).inverse
  have hd := D.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
  apply hd.congr_deriv
  have hi := (G.central_valid hg ha).undo (Y₀ t)
  simp only [scaledGen,smul_apply,mul_apply_eq_comp,moveTo,mid,hi,sub_apply,
    one_apply_eq_self,smul_smul,map_smul,D]
  rw [one_div,one_div,one_div,mul_inv]

theorem Runs.high (hy : G.Runs k S f u v Z) (hp : G.Physical k a b S) (hg : g ≤ n)
    (ht : t ∈ Icc u v) (hx : S.x G.c t ∈ Icc a b)
    (he : f (S.x G.c t) = G.lc+S.α*r) :
    HasDerivWithinAt (Graded.high g Z) ((1/S.η) •
      (G.F (gradeOrder k) S S.e t (fstC g n (Z t)) - r • fstC g n (Z t) +
        G.topError k S (G.mid S) Z t)) (Icc u v) t := by
  apply ((fstC g n).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)).congr_deriv
  rw [map_smul,(hp.read_scaled hg hx _ _).1,he,scaled_star _ _ hp.tiny.pos,
    topError,residueAt,mid]

theorem Runs.low (hy : G.Runs k S f u v Z) (hp : G.Physical k a b S) (hg : g ≤ n)
    (ht : t ∈ Icc u v) (hx : S.x G.c t ∈ Icc a b) :
    HasDerivWithinAt (Graded.low g Z) ((1/(S.η*S.α)) •
      (G.lowerAt k S (f (S.x G.c t)) (S.x G.c t) (sndC g n (Z t)) +
        G.bottomError k S (G.mid S) Z t)) (Icc u v) t := by
  apply ((sndC g n).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)).congr_deriv
  rw [map_smul,(hp.read_scaled hg hx _ _).2,smul_smul,one_div,one_div,one_div,mul_inv,
    bottomError,residueAt,mid]


theorem Physical.run_carry (hp : G.Physical k a b S) (hg : g ≤ n)
    (hf : ContinuousOn f (Icc a b)) (hs : S.x G.c s ∈ Icc a b)
    (hu : MapsTo (S.x G.c) (Icc u v) (Icc a b)) (z : Vec n) :
    G.Runs k S f u v (fun t => G.carry k S f (G.mid S) t s z) := by
  simp_rw [carry_path]
  exact (hp.path hf hs hu _).scale hg hp.tiny.pos

theorem Physical.mid_initial (hp : G.Physical k a b S) (hg : g ≤ n)
    (hs : S.x G.c s ∈ Icc a b) (f : ℝ → ℝ) :
    G.carry k S f (G.mid S) s s = 1 :=
  hp.initial (T := G.mid S) hg hs (G.weights_valid hp.tiny.pos) f

end Graded
end ReturnLaws

