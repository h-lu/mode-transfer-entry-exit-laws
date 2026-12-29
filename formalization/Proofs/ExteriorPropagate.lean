module

public import Statement
public import Proofs.ExteriorUniform
public import Proofs.WindowReconstruct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The regular-piece propagator and the exact rank-one transport -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

def endCost (K : ℝ) := firstCost K*K/decay K + errorCost K*(2*cost K)

theorem end_pos (hk : 0 < K) : 0 < endCost K :=
  add_pos (div_pos (mul_pos (first_pos hk) hk) (decay_pos hk))
    (mul_pos (error_pos hk) (mul_pos (by norm_num) (cost_pos hk)))

theorem relax_end (hk : 0 < K) (he : 0 < η) (hl : 1 ≤ K*(b-a)) :
    trail K η a b ≤ K*η/decay K := by
  have hd := decay_pos hk
  rw [trail,neg_mul,neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (decay K*(b-a)/η)
  field_simp at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hk.le,
    mul_le_mul_of_nonneg_left hl hd.le,mul_pos hk he]

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem end_vector (hab : a < b) (hy : Runs f η a b Y) (he : Slow K η)
    (hl : 1 ≤ K*(b-a)) :
    ‖Y b - transport p b a (Y a)‖ ≤ endCost K*η*‖Y a‖ := by
  have ht := right_mem_Icc.mpr hab.le
  have hk := h.pos
  have hh := h.uniform hab hy he
  have hc := h.relaxation hy he.pos he.ready hh ht
  have hw := relax_end hk he.pos hl
  have hc' := hc.trans (add_le_add (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (first_pos hk).le (norm_nonneg _))) le_rfl)
  have hq := h.transport_error hab hy he.pos he.ready hh ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (amp p Y b • (p b).r) _).trans
  rw [map_scalar,smul_apply,outer,ContinuousLinearMap.smulRight_apply,smul_smul,
    ← sub_smul,norm_smul,Real.norm_eq_abs,h.line.norm ht,mul_one]
  exact (add_le_add hc' hq).trans_eq (by unfold endCost errorCost; ring)

theorem run (hs : s ∈ Icc a b) (η : ℝ) (v : Vec n) :
    Runs f η a b (fun t => flow f η t s v) := by
  intro x hx
  have hd := (normEvol_forward (evolves_of_continuous h.smooth η) h.rate hx hs).clm_apply
    (hasDerivWithinAt_const x (Icc a b) v)
  simpa only [map_zero,add_zero,mul_apply_eq_comp,smul_apply,Function.comp_apply,flow] using hd

theorem init (hs : s ∈ Icc a b) (η : ℝ) : flow f η s s = 1 := by
  simp [flow,normEvol,(evolves_of_continuous h.smooth η).self hs]

theorem transfer (hab : a < b) (he : Slow K η) (hl : 1 ≤ K*(b-a)) :
    ‖flow f η b a - transport p b a‖ ≤ endCost K * η := by
  have ha := left_mem_Icc.mpr hab.le
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (end_pos h.pos).le he.pos.le)
  intro v
  simpa only [sub_apply,h.init ha,one_apply_eq_self] using h.end_vector hab (h.run ha η v) he hl

theorem flow_bound (he : Slow K η) :
    OnPairs a b fun s t => ‖flow f η t s‖ ≤ 2*cost K := by
  intro s hs t ht
  have hc := cost_pos h.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rcases ht.1.eq_or_lt with rfl|hlt
  · rw [h.init hs,one_apply_eq_self]
    have hk := h.large
    have hg := growth_pos K
    apply le_mul_of_one_le_left (norm_nonneg _)
    unfold cost firstCost
    nlinarith [mul_pos hg h.pos]
  have hr := h.sub (Icc_subset_Icc hs.1 ht.2) hlt.le
  have hp := hr.uniform hlt (hr.run (left_mem_Icc.mpr hlt.le) η v) he _ (right_mem_Icc.mpr hlt.le)
  simpa only [h.init hs,one_apply_eq_self] using hp

end Road

end Window
end ReturnLaws
