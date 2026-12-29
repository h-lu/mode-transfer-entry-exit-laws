module

public import Statement
public import Proofs.PhysicalComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Polynomial bounds in both directions for the signed common coefficient -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Passage
variable {τ : ℝ}

theorem price_bounds (h : P.PhysicalData X δ S.e γ χ j β M μ B N C τ)
    (hc : G.Comparison S P X δ u v U) (hs : Tiny S) (hb : 0 < β) (k : ℕ) :
    let z := G.cutCoefficient S P X δ u v j k
    z ≠ 0 ∧ |z| ≤ B*N*U^2 ∧ |z|⁻¹ ≤ ((1/β)*N*U^2)/S.e^(j+(k-1)) := by
  have hv := hc.source.lower hc.target
  have hd := h.order.2
  have hi := P.along_pos δ P.u P.a
  have hn := hi.trans_le h.forward
  have h₀ := hb.trans_le hd
  have hz : 0 < |G.orientationFactor P S.ξ u v| := by
    by_contra! he
    have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg U) he
    linarith only [ht,hv.2.1]
  have ho : |G.orientationFactor P S.ξ u v|⁻¹ ≤ U^2 :=
    (inv_le_iff_one_le_mul₀ hz).mpr hv.2.1
  have he := hs.eps
  have ha := hs.pos
  dsimp only [cutCoefficient,incidentAt]
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_pos he _).ne'
    (abs_pos.mp h₀)) hi.ne') (abs_pos.mp hz)) (pow_pos ha _).ne',?_⟩
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (pow_pos he _),abs_of_pos hi,
    abs_of_pos (pow_pos ha _)]
  constructor
  · apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha.le hs.alpha)).trans
    have ht := (mul_le_of_le_one_left h₀.le (pow_le_one₀ (n := j) he.le hs.e_one)).trans h.coefficient
    have hw := hv.2.2.trans_eq (mul_one _)
    exact mul_le_mul (mul_le_mul ht h.forward hi.le (h₀.trans_le h.coefficient).le)
      hw hz.le (mul_pos (h₀.trans_le h.coefficient) hn).le
  have h₁ := one_div_le_one_div_of_le hb hd
  have h₂ := one_div_le_one_div_of_le (pow_pos he (k-1))
    (pow_le_pow_left₀ he.le hs.e_alpha (k-1))
  have hm := mul_le_mul (mul_le_mul h₁ h.backward (inv_pos.mpr hi).le
    (one_div_pos.mpr hb).le) ho (inv_pos.mpr hz).le (mul_pos (one_div_pos.mpr hb) hn).le
  have h₃ := mul_le_mul hm h₂ (one_div_pos.mpr (pow_pos ha _)).le
    (mul_nonneg (mul_pos (one_div_pos.mpr hb) hn).le (sq_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (one_div_pos.mpr (pow_pos he j)).le
  rw [pow_add]
  convert h₄ using 1 <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

end Graded
end ReturnLaws
