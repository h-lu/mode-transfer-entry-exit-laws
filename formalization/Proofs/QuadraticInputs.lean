module

public import Statement
public import Proofs.QuadraticBackward

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two incident columns at the saddle -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}
local notation "J" => Icc (0:ℝ) 1

def backwardK (M : ℝ) := 800*M^4

theorem backwardK_pos (hM : 0 < M) : 0 < backwardK M := by unfold backwardK; positivity

namespace Backward
variable (h : Backward e κ M f g u v)
include h

theorem initial_u (hu : u 1 = 1) (hv : v 1 = 0) (hx : x ∈ J) :
    ‖u x-1‖ ≤ 48*M^3*(e*logScale e) ∧ ‖v x‖ ≤ 32*M^2*Real.sqrt e := by
  have hb := h.bounded (by simp [hu]) (by simp [hv])
  have hd := h.displacement hx (fun _ ht => (hb _ ht).1) (fun _ ht => (hb _ ht).2)
  have hf := h.forced_uniform hx (fun _ ht => (hb _ ht).1) (fun _ ht => (hb _ ht).2)
  rw [hu,hv,norm_zero] at hd
  rw [hv,mul_zero,sub_zero] at hf
  have hh := add_le_add (weight_root h.toRootRegime hx.1) h.toRootRegime.log_root
  exact ⟨by linarith only [hd],by linarith only [hf,mul_le_mul_of_nonneg_left hh (sq_nonneg M)]⟩

theorem first_order (hu : u 1 = 1) (hv : v 1 = 0) (hx : x ∈ J) :
    ‖v x + ∫ t in x..1, kernel e κ x t * g t‖ ≤
      backwardK M * Real.sqrt e * (e * logScale e) := by
  have hb {y} (hy : y ∈ J) := h.initial_u hu hv hy
  have hi := h.integrated hx (fun _ ht => (hb ht).1) (fun _ ht => (hb ht).2)
  have hi₀ := Icc_subset_Icc_left (b := (1:ℝ)) hx.1
  have hc := (kernel_cont e κ x).continuousOn (s := Icc x 1)
  have hj := (h.second.cont.mono hi₀).fun_mul (h.cu.mono hi₀)
  have h₁ := h.v_step (right_mem_Icc.mpr zero_le_one) hx
  rw [hv,mul_zero,sub_zero,intervalIntegral.integral_symm] at h₁
  simp_rw [mul_sub,mul_one] at hi
  rw [intervalIntegral.integral_sub ((hc.fun_mul hj).intervalIntegrable_of_Icc hx.2)
    ((hc.fun_mul (h.second.cont.mono hi₀)).intervalIntegrable_of_Icc hx.2),
    show (∫ t in x..1, kernel e κ x t * (g t * u t)) = -v x by rw [h₁,neg_neg],
    ← neg_add',norm_neg] at hi
  have hl := h.log_pos
  have he := h.pos
  have hh := h.root
  have hm := h.mpos
  have hw := weight_root h.toRootRegime hx.1
  have hn : 0 ≤ M^4*(e*logScale e) := by positivity
  unfold backwardK
  linarith only [hi,mul_le_mul_of_nonneg_left hw hn,
    mul_le_mul_of_nonneg_left h.toRootRegime.log_root hn,
    mul_nonneg hn hh.le]

theorem initial_v (hu : u 1 = 0) (hv : v 1 = 1) (hx : x ∈ J) :
    ‖u x‖ ≤ 60*M^3*Real.sqrt e := by
  have hb := h.bounded (by simp [hu]) (by simp [hv])
  have hd := h.displacement hx (fun _ ht => (hb _ ht).1) (fun _ ht => (hb _ ht).2)
  rw [hu,hv,sub_zero,norm_one] at hd
  have hl : M ≤ M^3 := by simpa using h.mpow (show 1 ≤ 3 by decide)
  linarith only [hd,mul_le_mul_of_nonneg_right hl h.root.le,
    mul_le_mul_of_nonneg_left h.toRootRegime.log_root (pow_nonneg h.mpos.le 3)]

theorem second_order (hu : u 1 = 0) (hv : v 1 = 1) (hx : x ∈ J) :
    ‖v x - kernel e κ x 1‖ ≤ backwardK M*(e*logScale e) := by
  have hb := h.bounded (by simp [hu]) (by simp [hv])
  have hi := h.forced hx (fun _ ht => h.initial_v hu hv ht) (fun _ ht => (hb _ ht).2)
  rw [hv,mul_one] at hi
  have h₁ := mul_le_mul_of_nonneg_left (weight_root h.toRootRegime hx.1) h.root.le
  rw [Real.mul_self_sqrt h.pos.le] at h₁
  have hk := h₁.trans h.toRootRegime.le_log
  have he := h.pos
  have hl := h.log_pos
  have hm := h.mpos
  have hn : 0 ≤ e*logScale e := by positivity
  have hh := h.mpow (show 2 ≤ 4 by decide)
  unfold backwardK
  linarith only [hi,mul_le_mul_of_nonneg_left hk (pow_nonneg hm.le 4),
    mul_le_mul_of_nonneg_left h.small (mul_nonneg (pow_nonneg hm.le 4) hn),
    mul_le_mul_of_nonneg_right hh hn,mul_nonneg (pow_nonneg hm.le 4) hn]

end Backward
end Quadratic
end ReturnLaws
