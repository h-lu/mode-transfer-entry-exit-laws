module

public import Statement
public import Proofs.WindowActionParts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint logarithms and their first-order control under a fixed matrix -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def cutLog (W : Window n) (f : ℝ → Op n) (e : ℝ) :=
  (Real.log (W.Q f e W.a) - Real.log (W.Q f e W.b)) / 4

def fixedLogGain (W : Window n) (f : ℝ → Op n) (e : ℝ) := W.H f e + W.cutLog f e

theorem exp_gain (ha : 0 < W.Q f e W.a) (hb : 0 < W.Q f e W.b) :
    Real.exp (W.fixedLogGain f e) = Real.exp (W.H f e) *
      (W.Q f e W.a / W.Q f e W.b)^(1/4:ℝ) := by
  rw [fixedLogGain,Real.exp_add,cutLog,Real.rpow_def_of_pos (div_pos ha hb),Real.log_div ha.ne' hb.ne']
  ring_nf

theorem small_lip {g : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ g 0) :
    ∃ C > 0, Small fun e => |g e - g 0| ≤ C*e := by
  obtain ⟨K,U,hu,hk⟩ := (hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu,self_mem_nhdsWithin] with e he hp
  have hr : 0 < e := hp
  have hh := hk.dist_le_mul _ he _ (mem_of_mem_nhds hu)
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hr] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem fixed_cut_smooth (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (fun e => W.Q f e t) 0 := by
  simpa only [Function.comp_def,Function.uncurry] using!
    (h.fixed_Q ht).comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)

theorem positive_cuts :
    ∀ᶠ e in 𝓝 0, 0 < W.Q f e W.a ∧ 0 < W.Q f e W.b := by
  have hu : Turns (W.Q f 0) W.a W.l W.r W.b := h.turns_zero
  have hd := hu.2.2.2.2.2.2.2.2
  exact ((h.fixed_cut_smooth (left_mem_Icc.mpr h.span.le)).continuousAt.eventually
      (lt_mem_nhds (hd W.a (.inl ⟨le_rfl,hu.1⟩)))).and
    ((h.fixed_cut_smooth (right_mem_Icc.mpr h.span.le)).continuousAt.eventually
      (lt_mem_nhds (hd W.b (.inr ⟨hu.2.2.1,le_rfl⟩))))

theorem gain_error :
    let d := ∫ t in W.a..W.b, W.firstVariation f t
    ∃ C > 0, Small fun e => |W.fixedLogGain f e - (d.re + W.cutLog f 0)| ≤ C*e ∧
      |W.phase f e/e - (W.phase f 0/e + d.im)| ≤ C*e := by
  have hp := h.positive_cuts.self_of_nhds
  have hd : ContDiffAt ℝ ∞ (W.cutLog f) 0 :=
    (((h.fixed_cut_smooth (left_mem_Icc.mpr h.span.le)).log hp.1.ne').sub
      ((h.fixed_cut_smooth (right_mem_Icc.mpr h.span.le)).log hp.2.ne')).div_const 4
  obtain ⟨C,hC,h₁⟩ := h.action_error
  obtain ⟨K,hK,h₂⟩ := small_lip hd
  refine ⟨C+K,add_pos hC hK,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with e he hf hp
  rw [add_mul]
  constructor
  · rw [fixedLogGain,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add he.1 hf)
  exact he.2.trans (le_add_of_nonneg_right (mul_nonneg hK.le (show 0 < e from hp).le))

end Family

end Window
end ReturnLaws
