module

public import Statement
public import Proofs.WindowRoute

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Only free ends of the whole subinterval pay the turning-point weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

theorem edge_le (he : 0 < η) (hu : η ≤ 1) (hb : x = b → x = a) :
    edge η a x ≤ edge η b x := by
  by_cases hx : x = b
  · rw [edge,ite_eq_left (hb hx),edge,ite_eq_left hx]
  exact (edge_high he hu _ _).trans_eq (ite_eq_right hx).symm

theorem flow_chain (hn : 0 < n) (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : u ∈ Icc a b) :
    flow f η x y * flow f η y u = flow f η x u :=
  normEvol_chain (evolves_of_continuous hf η) ((absc_continuous hn).comp_continuousOn hf)
    hx hy hz

theorem Cap.join (hc : Cap (flow f η) η a u C) (hd : Cap (flow f η) η u b D)
    (hn : 0 < n) (hf : ContinuousOn f (Icc a b)) (he : 0 < η) (hu : η ≤ 1)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hm : u ∈ Icc a b) :
    Cap (flow f η) η a b (D*C) := by
  intro s hs t ht
  have hcp := zero_le_one.trans hC
  have hdp := zero_le_one.trans hD
  have hsp := zero_le_one.trans (edge_low he hu a s)
  have htp := zero_le_one.trans (edge_low he hu b t)
  rcases le_total t u with hl|hl
  · apply (hc s ⟨hs.1,ht.1.trans hl⟩ t ⟨ht.1,hl⟩).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (le_mul_of_one_le_left hcp hD) (edge_le he hu (by intro h; linarith only [h,hl,hm.2]))
      (zero_le_one.trans (edge_low he hu u t)) (by positivity)) hsp
  rcases le_total u s with hr|hr
  · apply (hd s ⟨hr,hs.2⟩ t ht).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hdp hC) htp)
      (edge_le he hu (by intro h; linarith only [h,hr,hm.1]))
      (zero_le_one.trans (edge_low he hu u s)) (by positivity)
  rw [← flow_chain hn hf ⟨hs.1.trans ht.1,ht.2⟩ hm hs]
  have hv := hd u (left_mem_Icc.mpr hm.2) t ⟨hl,ht.2⟩
  have hw := hc s ⟨hs.1,hr⟩ u (right_mem_Icc.mpr hr)
  simp only [edge_self,mul_one] at hv hw
  exact ((norm_mul_le _ _).trans (mul_le_mul hv hw (norm_nonneg _) (by positivity))).trans_eq
    (by ring)

theorem Plain.cap (hp : Plain f η s t C) (he : 0 < η) (hu : η ≤ 1) :
    Cap (flow f η) η s t C := by
  intro x hx y hy
  have hv := hp.bound x hx y hy
  rw [mul_assoc]
  exact hv.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hv)
    (one_le_mul_of_one_le_of_one_le (edge_low he hu _ _) (edge_low he hu _ _)))

def productCap (C : ℝ) : List (Window n) → ℝ
  | [] => C
  | _::ws => productCap C ws * (C*C)

theorem productCap_large (hc : 1 ≤ C) (ws : List (Window n)) : 1 ≤ productCap C ws := by
  induction ws with
  | nil => exact hc
  | cons W ws ih => exact one_le_mul_of_one_le_of_one_le ih (one_le_mul_of_one_le_of_one_le hc hc)

theorem Route.cap (h : Route f η C s t ws) (hn : 0 < n) (hf : ContinuousOn f (Icc s t))
    (he : 0 < η) (hu : η ≤ 1) (hc : 1 ≤ C) :
    Cap (flow f η) η s t (productCap C ws) := by
  induction ws generalizing s with
  | nil => exact h.last.cap he hu
  | cons W ws ih =>
    obtain ⟨ha,hb,hl⟩ := h.order.cuts
    have hi := ha.trans hb
    have ho := (h.head.cap he hu).join h.window.bound hn
      (hf.mono (Icc_subset_Icc le_rfl hl.le)) he hu hc hc ⟨ha.le,hb.le⟩
    exact ho.join (ih h.tail (hf.mono (Icc_subset_Icc hi.le le_rfl))) hn hf he hu
      (one_le_mul_of_one_le_of_one_le hc hc) (productCap_large hc ws) ⟨hi.le,hl.le⟩

end Window
end ReturnLaws
