module

public import Statement
public import Proofs.WindowCoefficient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform absolute map error for the entire ordered product, including zeros -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

def errorCap (C : ℝ) : List (Window n) → ℝ
  | [] => C
  | _::ws => relayCost (productCap C ws) (relayCost C C C C C)
      (2*C*C) C (errorCap C ws)

theorem errorCap_pos (hc : 1 ≤ C) (ws : List (Window n)) : 0 < errorCap C ws := by
  have hp := one_pos.trans_le hc
  induction ws with
  | nil => exact hp
  | cons W ws ih =>
    have hu := one_pos.trans_le (productCap_large hc ws)
    rw [errorCap]
    unfold relayCost
    positivity

def headGain (W : Window n) (f : ℝ → Op n) (p : ℝ → Line n) (s η : ℝ) :=
  W.cosine f η * W.gain f η p * lineGain p s W.a

theorem Route.head_bound (h : Route f η C s t (W::ws)) (hp : Exterior f s t (W::ws) p) :
    |W.headGain f p s η| ≤ 2*C*C := by
  have hv := h.window.factors p (h.cuts hp).1 (h.cuts hp).2
  have hd := h.head.factor p (h.order.take hp).1
  rw [headGain,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (W.cos_bound _ _) hv.high (abs_nonneg _) (by norm_num)) hd.high
    (abs_nonneg _) (by have := hv.pos; positivity)

theorem Route.head_estimate (h : Route f η C s t (W::ws)) (hp : Exterior f s t (W::ws) p)
    (hf : ContinuousOn f (Icc s t)) :
    ‖flow f η W.b s - W.headGain f p s η • outer (p W.b).r (p s).l‖ ≤
      relayCost C C C C C * η := by
  obtain ⟨ha,hb,hl⟩ := h.order.cuts
  have hc := h.order.take hp
  have he := h.head.action p hc.1
  rw [map_scalar] at he
  have hn := (hc.1.2 _ (left_mem_Icc.mpr ha.le)).1.dim
  rw [← flow_chain hn hf ⟨(ha.trans hb).le,hl.le⟩ ⟨ha.le,(hb.trans hl).le⟩
    (left_mem_Icc.mpr h.order.1.le)]
  exact relay he (h.window.action p (h.cuts hp).1 (h.cuts hp).2) (h.dual hp)
    (h.head.factor p hc.1).high (h.window.bound.full hb.le)

theorem Route.dyad (h : Route f η C s t ws) (hp : Exterior f s t ws p)
    (hf : ContinuousOn f (Icc s t)) (hn : 0 < n) (he : 0 < η) (hu : η ≤ 1) (hc : 1 ≤ C) :
    ‖flow f η t s - (totalGain f η p t ws s * oscillation f η ws) • outer (p t).r (p s).l‖ ≤
      errorCap C ws * η := by
  induction ws generalizing s with
  | nil =>
    simpa only [map_scalar,errorCap,totalGain,oscillation,List.map_nil,List.prod_nil,mul_one]
      using h.last.action p (exterior_nil.mp hp)
  | cons W ws ih =>
    obtain ⟨ha,hb,hl⟩ := h.order.cuts
    have hm : W.b ∈ Icc s t := ⟨(ha.trans hb).le,hl.le⟩
    have ht := hf.mono (Icc_subset_Icc hm.1 le_rfl)
    have hv := (h.cuts hp).2
    have hs := dyad_action hv.2 hv.1.2.2 (ih h.tail (h.order.take hp).2 ht)
    have hh := relay (h.head_estimate hp hf) hs (h.dual hp) (h.head_bound hp)
      ((h.tail.cap hn ht he hu hc).full hl.le)
    rw [flow_chain hn hf (right_mem_Icc.mpr h.order.1.le) hm (left_mem_Icc.mpr h.order.1.le)] at hh
    rw [totalGain,osc_cons,show totalGain f η p t ws W.b * (W.gain f η p * lineGain p s W.a) *
      (W.cosine f η * oscillation f η ws) =
        totalGain f η p t ws W.b * oscillation f η ws * W.headGain f p s η by unfold headGain; ring]
    exact hh

theorem Route.absolute (h : Route f η C s t ws) (hp : Exterior f s t ws p)
    (hf : ContinuousOn f (Icc s t)) (hn : 0 < n) (he : 0 < η) (hu : η ≤ 1) (hc : 1 ≤ C) :
    ‖flow f η t s - oscillation f η ws • compose f η p t ws s‖ ≤ errorCap C ws * η := by
  rw [h.compose_eq hp,smul_smul,mul_comm]
  exact h.dyad hp hf hn he hu hc

end Window
end ReturnLaws
