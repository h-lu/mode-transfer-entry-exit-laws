module

public import Statement
public import Proofs.GradeDrift
public import Proofs.GradeInside

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact equations in the varying tail dilation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}

theorem lift_prod (hg : g ≤ n) (D E : Op g) :
    liftOp n (D*E) = liftOp n D * liftOp n E := by
  apply ContinuousLinearMap.ext
  intro y
  apply vec_eq (g := g) <;> simp only [mul_apply_eq_comp,fst_lift hg,snd_lift hg]

theorem tail_inv (G : Graded n g q) (ha : 0 < S.α) (ht : t ≠ 0) :
    (G.tailScale S t).inverse = (G.outerD t).inverse * (G.weights S.α).inverse :=
  ((G.weights_valid ha).prod (G.outer_valid ht)).inv_eq

theorem tail_valid (G : Graded n g q) (ha : 0 < S.α) (ht : t ≠ 0) :
    InversePair (G.tailScale S t) (G.tailScale S t).inverse := by
  rw [tail_inv _ ha ht]
  exact (G.weights_valid ha).prod (G.outer_valid ht)

theorem carry_tail (G : Graded n g q) (k : ℕ) (hg : g ≤ n) (ha : 0 < S.α)
    (ht : t ≠ 0) (f : ℝ → ℝ) (s : ℝ) :
    G.carry k S f (G.tailScale S) t s =
      liftOp n (G.outerD t).inverse * G.carry k S f (G.mid S) t s * liftOp n (G.outerD s) := by
  rw [carry,outOf,G.tail_inv ha ht]
  simp only [carry,outOf,into,tailScale,mid,lift_prod hg,mul_assoc]

theorem defect_tail (G : Graded n g q) (k : ℕ) (hg : g ≤ n) (ha : 0 < S.α)
    (ht : t ≠ 0) (x : ℝ) (y : Vec n) :
    G.defect k S (G.tailScale S t) x (liftOp n (G.outerD t).inverse y) =
      liftOp n (G.outerD t).inverse (G.defect k S (G.weights S.α) x y) := by
  rw [defect,G.tail_inv ha ht]
  simp only [defect,tailScale,lift_prod hg,mul_apply_eq_comp,
    (lift_valid hg (G.outer_valid ht)).undo]

def topNoise (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (1/S.η) • ((1/S.α) • ((fstC g n).comp (G.defect k S (G.tailScale S t) (S.x G.c t))))

def botNoise (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (1/(S.η*S.α)) • ((sndC g n).comp (G.defect k S (G.tailScale S t) (S.x G.c t)))

def offset (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  G.H k S S.e t - (G.f (gradeOrder k) S S.e t/|t|) • 1

def topForce (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (G.conn t).comp (fstC g n) + G.topNoise k S t


def topRhs (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (|t|/S.η) • ((G.offset k S t).comp (fstC g n)) + G.topForce k S t

def botRhs (G : Graded n g q) (k : ℕ) (S : Scale q) (σ t : ℝ) :=
  (1/(S.η*S.α)) • ((G.bottomOp k S σ t).comp (sndC g n)) + G.botNoise k S t

structure Travels (G : Graded n g q) (k : ℕ) (S : Scale q) (σ u v : ℝ)
    (Z : ℝ → Vec n) : Prop where
  top : ∀ t ∈ Icc u v, HasDerivWithinAt (high g Z) (G.topRhs k S t (Z t)) (Icc u v) t
  bot : ∀ t ∈ Icc u v, HasDerivWithinAt (low g Z) (G.botRhs k S σ t (Z t)) (Icc u v) t

theorem offset_apply (G : Graded n g q) (k : ℕ) (S : Scale q) (ht : t ≠ 0) (z : Vec g) :
    (|t|/S.η) • G.offset k S t ((G.outerD t).inverse z) =
      (1/S.η) • (G.outerD t).inverse (G.F (gradeOrder k) S S.e t z -
        G.f (gradeOrder k) S S.e t • z) := by
  rw [offset,H,sub_apply,smul_apply,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    (G.outer_valid ht).undo,one_apply_eq_self,smul_sub,smul_smul,smul_smul,
    map_sub,map_smul,smul_sub,smul_smul]
  have hp := abs_ne_zero.mpr ht
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm S.η,
    mul_div_mul_left _ _ hp,mul_div_mul_left _ _ hp,one_div,inv_mul_eq_div]

theorem Runs.to_high (hy : G.Runs k S (G.rate (gradeOrder k) S) u v Z)
    (hp : G.Physical k a b S) (hg : g ≤ n)
    (ht : t ∈ Icc u v) (hx : S.x G.c t ∈ Icc a b) (hn : t ≠ 0) :
    HasDerivWithinAt (Graded.high g (moveTo G.outerD Z))
      (G.topRhs k S t (moveTo G.outerD Z t)) (Icc u v) t := by
  have hf := G.rate_eq hp.tiny.pos (gradeOrder k) (S.x G.c t)
  rw [t_x hp.tiny.pos] at hf
  have hh := (G.outer_inv_deriv hn).hasDerivWithinAt.clm_apply (hy.high hp hg ht hx hf)
  have he : Graded.high g (moveTo G.outerD Z) =
      (fun t => (G.outerD t).inverse (Graded.high g Z t)) := by
    funext x
    rw [Graded.high,moveTo,fst_lift hg,Graded.high]
  rw [he]
  apply hh.congr_deriv
  simp only [topRhs,topForce,topNoise,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    moveTo,fst_lift hg,G.offset_apply k S hn,G.defect_tail k hg hp.tiny.pos hn,Graded.high,
    topError,residueAt,mid,mul_apply_eq_comp,map_smul,map_add,smul_add]
  abel

theorem Runs.travel (hy : G.Runs k S (G.rate (gradeOrder k) S) u v Z)
    (hE : G.Exterior k a b R₀ M S) (hw : G.Wing a b R₀ S σ u v) :
    G.Travels k S σ u v (moveTo G.outerD Z) := by
  have hg := hE.short.1.2.1
  refine ⟨fun t ht => hy.to_high hE.phys hg ht (hw.loc _ ht).2 (hE.ne (hw.loc _ ht)),?_⟩
  intro t ht
  have hx := hw.loc _ ht
  have hh := hy.low hE.phys hg ht hx.2
  have he : Graded.low g (moveTo G.outerD Z) = Graded.low g Z := by
    funext x
    rw [Graded.low,moveTo,snd_lift hg,Graded.low]
  rw [he]
  apply hh.congr_deriv
  simp only [botRhs,botNoise,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    moveTo,snd_lift hg,hE.bottom_eq hx (hw.side _ ht),
    G.defect_tail k hg hE.phys.tiny.pos (hE.ne hx),bottomError,residueAt,mid,smul_add]

theorem Travels.congr (hy : G.Travels k S σ u v Z) (he : EqOn Y₀ Z (Icc u v)) :
    G.Travels k S σ u v Y₀ := by
  constructor <;> intro x hx <;> rw [he hx]
  · exact (hy.top x hx).congr (fun t ht => congrArg (fstC g n) (he ht))
      (congrArg (fstC g n) (he hx))
  exact (hy.bot x hx).congr (fun t ht => congrArg (sndC g n) (he ht))
    (congrArg (sndC g n) (he hx))

namespace Exterior
variable (hE : G.Exterior k a b R₀ M S)
include hE

theorem travel (hw : G.Wing a b R₀ S σ u v) (hs : S.x G.c s ∈ Icc a b) (y : Vec n) :
    G.Travels k S σ u v (fun t => G.outside k S t s y) := by
  have hg := hE.short.1.2.1
  have hu : MapsTo (S.x G.c) (Icc u v) (Icc a b) := fun t ht => (hw.loc t ht).2
  apply ((hE.phys.run_carry hg hE.phys.rate hs hu (liftOp n (G.outerD s) y)).travel hE hw).congr
  intro t ht
  simp only [outside,G.carry_tail k hg hE.phys.tiny.pos (hE.ne (hw.loc _ ht)),
    mul_apply_eq_comp,moveTo]

theorem outside_initial (ht : G.There a b R₀ S t) : G.outside k S t t = 1 :=
  hE.phys.initial (T := G.tailScale S) hE.short.1.2.1 ht.2 (hE.dilation ht).inv _

end Exterior
end Graded
end ReturnLaws
