module

public import Statement
public import Proofs.MassCoefficient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact mass differential equation and control of its entrance value -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem Shape.coefficient (h : S.Shape e d x r K L C) :
    |S.coeffAlong e d x - S.D.projected e x| ≤ K*colCost K C S.D.p*S.m e d x := by
  have hp := pow_pos h.m (S.D.p+1)
  rw [coeffAlong,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    mul_comm (S.m e d x^_)]
  exact h.col_error.trans_eq (by ring)

theorem Axes.W_deriv (h : S.Axes e d x) (hm : 0 < S.m e d x) (hp : 1 ≤ S.D.p) :
    HasDerivAt (S.W e d) (-(S.D.p:ℝ)/e * S.M e d x^S.D.p * S.coeffAlong e d x) x := by
  have hq := (M_deriv h.line d).div h.m_deriv hm.ne'
  apply (hq.pow S.D.p).congr_deriv
  have hx := Nat.sub_add_cancel hp
  change ((S.D.p:ℝ) * (S.M e d x / S.m e d x)^(S.D.p-1) * _ : ℝ) = _
  change _ = -(S.D.p:ℝ)/e * S.M e d x^S.D.p *
    (S.D.P.dual e x (S.source e d x)/S.m e d x^(S.D.p+1))
  have hf (v : ℝ) : v^S.D.p = v^(S.D.p-1)*v := by rw [← pow_succ,hx]
  rw [pow_succ _ S.D.p,hf (S.M e d x),hf (S.m e d x),div_pow]
  have he := h.line.pos
  field_simp
  ring

theorem inv_power_error (p : ℕ) : ∃ M > 0, ∃ r > 0, ∀ v : ℝ, |v-1| < r →
    |(v⁻¹)^p - 1| ≤ M*|v-1| := by
  have hh : ContDiffAt ℝ 1 (fun v : ℝ => (v⁻¹)^p) 1 := by fun_prop (disch := norm_num)
  obtain ⟨K,U,hU,hk⟩ := hh.exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨K+1,by positivity,r,hr,?_⟩
  intro v hv
  have hm := hk.dist_le_mul v (hs (by simpa [Metric.mem_ball,Real.dist_eq] using hv)) 1
    (mem_of_mem_nhds hU)
  rw [Real.dist_eq,Real.dist_eq,inv_one,one_pow] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _))

theorem Stage.start_error (hs : S.Stage) (hξ : 0 < ξ) (C : ℝ) :
    ∃ B > 0, Small fun e => ∀ d > 0, S.Entrance e d C ξ →
      (S.fromU = false → S.W e d S.left = 1) ∧
      |S.W e d S.left - 1| ≤ B * Real.exp (-ξ/e) := by
  obtain ⟨M,hM,r,hr,hm⟩ := inv_power_error S.D.p
  have h₀ := hs.regular.line hs.admissible.controlled
    (show S.left ∈ Ioo S.D.P.u S.D.P.v from ⟨hs.left_mem.1,hs.left_mem.2.trans hs.regular.span.2⟩)
  refine ⟨max 1 (M*C),one_pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ScaleLimit.linear hξ C,ScaleLimit.id_zero.eventually (gt_mem_nhds hr),
    hs.dlin,tube_at (P := fun e x => S.D.P.Line e x) h₀] with e he he' hl ht
  intro d hd hi
  constructor
  · intro hu
    rw [W,(hi.2.2.1 hu).1,div_self (M_pos ht hl hd).ne',one_pow]
  have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans hi.2.1
  have hb := hm _ (hh.trans_lt (he.trans_lt he'))
  rw [inv_div] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left hh hM.le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem Shape.lower (h : S.Shape e d x r K L C) (hc : 0 < S.D.c)
    (hk : K*colCost K C S.D.p*S.m e d x ≤ S.D.c/4)
    (hp : |S.D.projected e x - S.D.c| ≤ |S.D.c|/4) :
    S.D.c/2 ≤ S.coeffAlong e d x := by
  rw [abs_of_pos hc] at hp
  linarith only [(abs_le.mp (h.coefficient.trans hk)).1,(abs_le.mp hp).1]


structure Gradient (S : Shot s) (e d x B : ℝ) : Prop where
  pos : 0 < S.W e d x
  lower : S.D.c/2 ≤ S.coeffAlong e d x
  close : |S.coeffAlong e d x - S.D.c| ≤ B*(|x-S.D.P.b|+e+S.m e d x)
  slope : HasDerivAt (S.W e d)
    (-(S.D.p:ℝ)/e * S.M e d x^S.D.p * S.coeffAlong e d x) x
  decreasing : deriv (S.W e d) x < 0

theorem Shape.gradient (h : S.Shape e d x r K L C) (ha : S.Axes e d x) (hc : 0 < S.D.c)
    (hM : 0 < S.M e d x) (hk : K*colCost K C S.D.p*S.m e d x ≤ S.D.c/4)
    (hp : |S.D.projected e x - S.D.c| ≤ |S.D.c|/4)
    (hx : |S.D.projected e x - S.D.c| ≤ B*(|x-S.D.P.b|+e))
    (hb : K*colCost K C S.D.p ≤ B) :
    S.Gradient e d x B := by
  have hl := h.lower hc hk hp
  have hv := ha.W_deriv h.m h.box.order
  refine ⟨pow_pos (div_pos hM h.m) _,hl,?_,hv,?_⟩
  · apply (abs_sub_le _ (S.D.projected e x) _).trans
    rw [mul_add B (_+_),add_comm (B*(_+_))]
    exact add_le_add (h.coefficient.trans (mul_le_mul_of_nonneg_right hb h.m.le)) hx
  rw [hv.deriv]
  have h₁ := (half_pos hc).trans_le hl
  have hn : 0 < (S.D.p:ℝ) := Nat.cast_pos.mpr h.box.order
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos hn) h.box.line.pos) (pow_pos hM _)) h₁

end Shot
end ReturnLaws
