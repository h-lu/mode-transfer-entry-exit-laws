module

public import Statement
public import Proofs.ReturnGeometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Second order local estimate for the pivot with the undisplaced slope -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

theorem log_distance {a b d : ℝ} (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    |Real.log a - Real.log b| ≤ |a-b|/d := by
  have h₀ (x y : ℝ) (hx : d ≤ x) (hy : d ≤ y) :
      Real.log x - Real.log y ≤ |x-y|/d := by
    have hp := hd.trans_le hx
    have hq := hd.trans_le hy
    rw [← Real.log_div hp.ne' hq.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans
    rw [div_sub_one hq.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hq.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hy)
  have hh := h₀ b a hb ha
  rw [abs_sub_comm] at hh
  exact abs_le.mpr ⟨by linarith only [hh],h₀ _ _ ha hb⟩

theorem wave_log (P : Passage n d m) (δ z t : ℝ) (he : 0 < e) :
    P.pivot δ e t - z = e * Real.log (P.wave δ e z t) := by
  rw [wave,Real.log_exp,mul_div_cancel₀ _ he.ne']

theorem Ramp.taylor (h : P.Ramp δ e M) (hl : Limited P.lam P.u P.v M)
    (hs : s ∈ Icc P.u P.v) (hx : x ∈ Icc P.u P.v) :
    |P.pivot δ e x - P.pivot δ e s - P.lam s*(x-s)| ≤
      (M*|x-s| + e*M)*|x-s| := by
  let f := fun t => P.pivot δ e t - P.lam s*t
  have hu := uIcc_subset_Icc hs hx
  have he := h.step
  have hp : Limited f (min s x) (max s x) (M*|x-s|+e*M) := by
    intro t ht
    have ht' := hu ht
    have hv := ((h.derivative t ht').sub ((hasDerivAt_id' t).const_mul (P.lam s)).hasDerivWithinAt).mono hu
    refine ⟨_,hv,?_⟩
    rw [mul_one,Real.norm_eq_abs,pace,add_sub_right_comm]
    have hh := hl.dist ht' hs
    rw [Real.norm_eq_abs] at hh
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos he]
    exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) h.pos.le))
      (mul_le_mul_of_nonneg_left (h.slope t ht') he.le)
  have hh := hp.dist (right_mem_uIcc (a := s) (b := x)) left_mem_uIcc
  rw [Real.norm_eq_abs] at hh
  exact le_trans (le_of_eq (congrArg abs (show _ = f x - f s by dsimp [f]; ring))) hh

end Passage
end ReturnLaws
