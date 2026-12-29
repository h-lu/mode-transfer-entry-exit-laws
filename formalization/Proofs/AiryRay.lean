module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Airy rays and the decay of the rescaled cubic on a compact deformation -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

/-- A direction along which the exponential of the cubic decays. -/
def Sector (d : ℂ) := (d^3).re < 0

def cubic (x : ℝ) (z : ℂ) := z^3/3 - x*z
def atom (n : ℕ) (x : ℝ) (z : ℂ) := z^n * exp (cubic x z)
def line (z d : ℂ) (t : ℝ) := z + d*t
def ray (n : ℕ) (x : ℝ) (z d : ℂ) :=
  ∫ t : ℝ in Ioi 0, d * atom n x (line z d t)

theorem atom_cts (n : ℕ) : Continuous (fun v : ℝ × ℂ => atom n v.1 v.2) := by
  unfold atom cubic
  fun_prop

theorem atom_diff (n : ℕ) (x : ℝ) : Differentiable ℂ (atom n x) := by
  unfold atom cubic
  fun_prop

theorem line_deriv (z d : ℂ) (t : ℝ) : HasDerivAt (line z d) d t := by
  unfold line
  simpa only [mul_one,Complex.ofRealCLM_apply,Complex.ofReal_one] using ((Complex.ofRealCLM.hasDerivAt.const_mul d).const_add z
    (x := t))

theorem line_cts (z d : ℂ) : Continuous (line z d) :=
  continuous_iff_continuousAt.mpr fun t => (line_deriv z d t).continuousAt

theorem cubic_rescale (x : ℝ) (z d : ℂ) (ht : 0 < t) :
    cubic (x*t⁻¹^2) (z*(t⁻¹:ℝ)+d) = cubic x (line z d t) / (t:ℂ)^3 := by
  unfold cubic line
  push_cast
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- A compact deformation stays in the region of uniform exponential decay.
The rescaled exponent extends continuously to inverse radius zero. -/
theorem scaled_decay {J : Set ℝ} (hJ : IsCompact J)
    {X : ℝ → ℝ} {Z D : ℝ → ℂ} (hx : Continuous X) (hz : Continuous Z)
    (hd : Continuous D) (hs : ∀ i ∈ J, Sector (D i)) :
    ∀ᶠ t : ℝ in atTop, ∀ i ∈ J, (cubic (X i) (line (Z i) (D i) t)).re ≤ -2*t := by
  let f := fun p : ℝ × ℝ => (cubic (X p.1 * p.2^2) (Z p.1*p.2+D p.1)).re + 2*p.2^2
  have hc : Continuous f := by unfold f cubic; fun_prop
  have ho : IsOpen {p | f p < 0} := isOpen_lt hc continuous_const
  have hi : J ×ˢ {(0:ℝ)} ⊆ {p | f p < 0} := by
    rintro ⟨i,t⟩ ⟨hi,ht⟩
    obtain rfl : t = 0 := ht
    have he := hs i hi
    simp only [Sector] at he
    simpa [f,cubic,div_ofNat_re] using (div_neg_of_neg_of_pos he (by norm_num : (0:ℝ) < 3))
  obtain ⟨U,V,_,hv,hu,hv',hh⟩ := generalized_tube_lemma hJ isCompact_singleton ho hi
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_inv_atTop_zero.eventually
    (hv.mem_nhds (hv' rfl))] with t ht ht' i hi
  have h : f (i,t⁻¹) < 0 := hh (show (i,t⁻¹) ∈ U ×ˢ V from ⟨hu hi,ht'⟩)
  dsimp only [f] at h
  rw [cubic_rescale _ _ _ ht,← Complex.ofReal_pow,div_ofReal_re] at h
  apply (div_le_div_iff_of_pos_right (pow_pos ht 3)).mp
  rw [show -2*t/t^3 = -(2*t⁻¹^2) by field_simp]
  linarith only [h]

end Airy
end ReturnLaws
