module

public import Statement
public import Proofs.GradeFilter

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Spectral and entry formulas for the two level dilations -/

section
variable {n : ℕ} {T U : Op n} {D : Fin n → ℝ}

theorem cp_swap (A B : Op n) : cp (A*B) = cp (B*A) := by
  rw [cp,cp,mat_mul,mat_mul,Matrix.map_mul,Matrix.map_mul,Matrix.charpoly_mul_comm]

theorem InversePair.similar (h : InversePair T U) (A : Op n) :
    cp (U*A*T) = cp A := by rw [cp_swap,← mul_assoc,h.1,one_mul]

theorem InversePair.absc (h : InversePair T U) (A : Op n) :
    absc (U*A*T) = absc A := by simp only [ReturnLaws.absc,h.similar]

def diagOp (D : Fin n → ℝ) : Op n := op (fun i j => if i = j then D i else 0)

theorem mat_diag (D : Fin n → ℝ) : mat (diagOp D) = Matrix.diagonal D := by
  ext i j
  by_cases h : i = j <;> simp [diagOp,h]

theorem diag_mul (D : Fin n → ℝ) (A : Op n) (i j : Fin n) :
    mat (diagOp D * A) i j = D i * mat A i j := by
  rw [mat_mul,mat_diag,Matrix.diagonal_mul]

theorem mul_diag (D : Fin n → ℝ) (A : Op n) (i j : Fin n) :
    mat (A * diagOp D) i j = mat A i j * D j := by
  rw [mat_mul,mat_diag,Matrix.mul_diagonal]

theorem diag_pair (hD : ∀ i, D i ≠ 0) : InversePair (diagOp D) (diagOp (fun i => (D i)⁻¹)) := by
  constructor <;> apply mat_injective <;> ext i j <;> rw [diag_mul,mat_one] <;>
    by_cases h : i = j <;> simp [diagOp,Matrix.one_apply,h,hD]

theorem diag_inverse (hD : ∀ i, D i ≠ 0) :
    (diagOp D).inverse = diagOp (fun i => (D i)⁻¹) :=
  ContinuousLinearMap.inverse_eq (diag_pair hD).1 (diag_pair hD).2

theorem diag_valid (hD : ∀ i, D i ≠ 0) :
    InversePair (diagOp D) (diagOp D).inverse := by rw [diag_inverse hD]; exact diag_pair hD

theorem diag_entry (hD : ∀ i, D i ≠ 0) (A : Op n) (i j : Fin n) :
    mat ((diagOp D).inverse * A * diagOp D) i j = (D j / D i) * mat A i j := by
  rw [diag_inverse hD,mul_diag,diag_mul,div_eq_mul_inv]
  ring

end

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

theorem weights_valid (G : Graded n g q) (ha : 0 < α) :
    InversePair (G.weights α) (G.weights α).inverse :=
  diag_valid (D := fun i => α^G.level i) (fun _ => (pow_pos ha _).ne')

theorem outer_valid (G : Graded n g q) (ht : t ≠ 0) :
    InversePair (G.outerD t) (G.outerD t).inverse :=
  diag_valid (D := fun i => |t|^G.power t i) (fun _ => (zpow_pos (abs_pos.mpr ht) _).ne')

theorem f_eq (G : Graded n g q) (ha : 0 < S.α) (J : ℕ) (e t : ℝ) :
    G.f J S e t = (absc (G.star J S.ξ e (S.x G.c t)) - G.lc)/S.α := by
  rw [f,F,absc_scale G.dim_pos _ (one_div_pos.mpr ha),(G.weights_valid ha).absc,
    absc_shift G.dim_pos,one_div,inv_mul_eq_div]

theorem absc_H (G : Graded n g q) (k : ℕ) (S : Scale q) (e : ℝ) (ht : t ≠ 0) :
    absc (G.H k S e t) = G.f (gradeOrder k) S e t / |t| := by
  rw [H,absc_scale G.dim_pos _ (one_div_pos.mpr (abs_pos.mpr ht)),(G.outer_valid ht).absc,
    one_div,inv_mul_eq_div]
  rfl

theorem rate_eq (G : Graded n g q) (ha : 0 < S.α) (J : ℕ) (x : ℝ) :
    G.rate J S x = G.lc + S.α * G.f J S S.e (S.t G.c x) := by
  rw [rate,G.f_eq ha,Scale.x,Scale.t,mul_div_cancel₀ _ ha.ne',add_sub_cancel,
    mul_div_cancel₀ _ ha.ne',add_sub_cancel]

theorem plus_sub (G : Graded n g q) (k : ℕ) (R C : ℝ) (ha : 0 < S.α) (x : ℝ) :
    G.plusRate k R C S x - G.rate (gradeOrder k) S x =
      S.α * bump g R C S.η (S.t G.c x) := by
  rw [G.rate_eq ha,plusRate,mul_add]
  ring

end Graded
end ReturnLaws
