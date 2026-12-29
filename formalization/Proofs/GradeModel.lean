module

public import Statement
public import Proofs.GradeRemainder
public import Proofs.GradeCoefficients

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## One smooth parameterization for central and tail matrices -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

abbrev Data (g q k : ℕ) := ℝ × ℝ × ℝ × Vec q × ℝ × Coeff g k

def excess (G : Graded n g q) (i j : Fin g) := G.level j - G.level i - 1

def atNat (X : Coeff g k) (i j : Fin g) (l : ℕ) := if h : l < k then X i j ⟨l,h⟩ else 0

def packet (G : Graded n g q) (X : Coeff g k) (t : ℝ) (i j : Fin g) :=
  ∑ l ∈ Finset.range (G.count i j), t^l * atNat X i j l

def model (G : Graded n g q) (k : ℕ) (p : Data g q k) :=
  let t := p.1
  let w := p.2.1
  let x := p.2.2.1
  let ξ := p.2.2.2.1
  let e := p.2.2.2.2.1
  let X := p.2.2.2.2.2
  G.limiting t w x + op fun i j =>
    G.packet X t i j + w^(G.excess i j) * t^(G.count i j) *
      G.residue (gradeOrder k) i j ((ξ,e),x)

theorem model_entry (G : Graded n g q) (X : Coeff g k) (t w x : ℝ) (ξ : Vec q) (e : ℝ)
    (i j : Fin g) :
    mat (G.model k (t,w,x,ξ,e,X)) i j =
      t * mat (G.D₀ x) i j + mat (G.upper w x) i j + (G.packet X t i j +
        w^(G.excess i j) * t^(G.count i j) * G.residue (gradeOrder k) i j ((ξ,e),x)) := by
  simp only [model,limiting,mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,
    mat_op,Matrix.of_apply]

theorem packet_smooth (G : Graded n g q) (i j : Fin g) :
    ContDiff ℝ ∞ (fun p : Data g q k => G.packet p.2.2.2.2.2 p.1 i j) := by
  unfold packet
  apply ContDiff.sum
  intro l _
  unfold atNat
  split_ifs <;> fun_prop

theorem Short.model_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b)
    (t w : ℝ) (X : Coeff g k) :
    ContDiffAt ℝ ∞ (G.model k) (t,w,x,0,0,X) := by
  let p : Data g q k := (t,w,x,0,0,X)
  have hd : ContDiffAt ℝ ∞ (fun z : Data g q k =>
      G.limiting z.1 z.2.1 z.2.2.1) p := by
    have hh : ContDiffAt ℝ ∞ (fun z : Data g q k => G.D₀ z.2.2.1) p :=
      (hs.diag_smooth.at_point hx).comp p (f := fun z => z.2.2.1) (by fun_prop)
    have hu := (Graded.upper_smooth (hs.upper_smooth.at_point hx) w).comp p
      (f := fun z => (z.2.1,z.2.2.1)) (by fun_prop)
    exact (contDiffAt_fst.smul hh).add hu
  unfold model
  apply hd.add
  apply array_smooth
  intro i j
  apply (G.packet_smooth (k := k) i j).contDiffAt.add
  apply ContDiffAt.mul (by fun_prop)
  exact (((hs.segments (gradeOrder k)).self_of_nhds x hx).smooth i j).comp p
    (f := fun z => ((z.2.2.2.1,z.2.2.2.2.1),z.2.2.1)) (by fun_prop)


theorem Short.model_base (hs : G.Short k a b) (hx : x ∈ Icc a b) (t w : ℝ) :
    G.model k (t,w,x,0,0,0) = G.limiting t w x := by
  apply mat_injective
  ext i j
  simp [model,packet,atNat,hs.residue_zero hx]

theorem Short.model_frozen (hs : G.Short k a b) (X : Coeff g k) (t : ℝ) :
    G.model k (t,0,G.c,0,0,X) = G.limiting t 0 G.c + op (G.packet X t) := by
  apply mat_injective
  ext i j
  simp [model,hs.residue_zero (Ioo_subset_Icc_self hs.center)]

theorem Short.packet_eq (hs : G.Short k a b) (S : Scale q) (e t : ℝ) (i j : Fin g) :
    G.packet (G.coeffs k S e) t i j =
      ∑ l ∈ Finset.range (G.count i j), G.monomial S t i j l *
        G.perturb (gradeOrder k) S.ξ e i j l := by
  apply Finset.sum_congr rfl
  intro l hl
  have hu := Finset.mem_range.mp hl
  rw [atNat,dite_eq_left (hu.trans_le (hs.count_le i j)),coeffs,ite_eq_left hu,monomial]
  ring

theorem Short.p_zero (hs : G.Short k a b) (S : Scale q) (t : ℝ) :
    G.P₀ k S t = G.model k (t,0,G.c,0,0,G.coeffs k S 0) := by
  rw [hs.model_frozen]
  unfold P₀
  rw [show G.packet (G.coeffs k S 0) t = _ from funext fun i => funext fun j =>
    hs.packet_eq S 0 t i j]
  rfl

theorem Short.p_one (hs : G.Short k a b) (S : Scale q) (t : ℝ) :
    G.P₁ k S t = G.model k (t,0,G.c,0,0,G.retained k S) := by
  rw [P₁,hs.p_zero,hs.model_frozen,hs.model_frozen,add_assoc]
  congr 1
  apply mat_injective
  ext i j
  simp only [mat_add,Matrix.add_apply,mat_op,Matrix.of_apply,packet,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hu := Finset.mem_range.mp hl
  simp only [atNat,dite_eq_left (hu.trans_le (hs.count_le i j)),retained,partialChange,coeffs,
    ite_eq_left hu,monomial]
  split_ifs <;> ring

end Graded
end ReturnLaws
