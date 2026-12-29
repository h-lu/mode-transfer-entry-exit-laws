module

public import Statement
public import Proofs.DuoQuadratic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The real residual factor is coprime and strictly separated -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

theorem root_iff : (cp (companion z)).eval w = 0 ↔ w = z ∨ w = conj z := by
  simp [roots,sub_eq_zero]

theorem twin_count (hw : (cp (companion z)).eval w = 0) :
    (cp (companion z)).rootMultiplicity w = if z.im = 0 then 2 else 1 := by
  have hn : cp (companion z) ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [roots] at hn ⊢
  rw [rootMultiplicity_mul hn,rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  rcases root_iff.mp hw with rfl|rfl
  · simp [eq_comm (a := w) (b := conj w),Complex.conj_eq_iff_im]
    split <;> simp
  · simp [Complex.conj_eq_iff_im]
    split <;> simp

namespace Twin
variable (h : Twin A z) (he : (mat A).charpoly = quadratic z*R)

include he in
theorem cp_factor : cp A = cp (companion z) * R.map (algebraMap ℝ ℂ) := by
  rw [cp,Matrix.charpoly_map,he,Polynomial.map_mul,expand,roots]

include h he

theorem separates (hw : (R.map (algebraMap ℝ ℂ)).eval w = 0) : w.re < z.re := by
  have ht : (cp A).eval w = 0 := by rw [cp_factor he,eval_mul,hw,mul_zero]
  have hn : cp A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hv : w ≠ z ∧ w ≠ conj z := by
    by_contra! ha
    have hl : w = z ∨ w = conj z := by tauto
    have hc : (cp A).rootMultiplicity w = if z.im = 0 then 2 else 1 := by
      rcases hl with h'|h'
      · exact h' ▸ h.first_count
      · exact h' ▸ h.second_count
    rw [cp_factor he] at hn hc
    rw [rootMultiplicity_mul hn,twin_count (root_iff.mpr hl)] at hc
    have hp := (rootMultiplicity_pos (right_ne_zero_of_mul hn)).mpr
      (show IsRoot (R.map (algebraMap ℝ ℂ)) w from hw)
    omega
  exact h.rest w ht hv.1 hv.2

theorem coprime : IsCoprime (quadratic z) R := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
  intro w
  rw [quadratic,← cp_eval]
  by_cases hw : (cp (companion z)).eval w = 0
  · right
    intro hu
    have he' := h.separates he (w := w) (by rw [eval_map,← aeval_def]; exact hu)
    rcases root_iff.mp hw with h'|h' <;> rw [h'] at he' <;> simp at he'
  exact Or.inl hw
end Twin

theorem degree_rest (he : (mat A).charpoly = quadratic z * R) : R.natDegree = n-2 := by
  have hn := (Matrix.charpoly_monic (mat A)).ne_zero
  have hh := Matrix.charpoly_natDegree_eq_dim (mat A)
  rw [he] at hn hh
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    quad_degree,Fintype.card_fin] at hh
  omega

end Duo
end ReturnLaws
