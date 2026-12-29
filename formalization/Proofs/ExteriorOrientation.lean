module

public import Statement
public import Proofs.ExteriorTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport of signs on regular segments and through one conversion -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {i₀ i₁ : Fin n}

theorem same_sign (hab : 0 < a*b) (hbc : 0 < b*C) : 0 < a*C := by
  have he := mul_pos hab hbc
  rw [show a*b*(b*C) = b^2*(a*C) by ring] at he
  exact pos_of_mul_pos_right he (sq_nonneg _)

theorem Section.oriented (h : Section f s t p) (hst : s ≤ t)
    (hs : ∀ x ∈ Icc s t, Shows i₀ (f x)) :
    0 < coordinate i₀ (p s).r * coordinate i₀ (p t).r := by
  let g := fun x => coordinate i₀ (p x).r
  have hc : ContinuousOn g (Icc s t) := fun x hx =>
    ((coordinate i₀).continuous.continuousAt.comp (h.smooth hx).1.continuousAt).continuousWithinAt
  have he (x) (hx : x ∈ Icc s t) : g x ≠ 0 := (hs x hx).2 _ _ (h.unit hx)
  rcases lt_or_gt_of_ne (he s (left_mem_Icc.mpr hst)) with hl|hl
  · apply mul_pos_of_neg_of_neg hl
    by_contra! ht
    obtain ⟨x,hx,hg⟩ := intermediate_value_Icc hst hc (show 0 ∈ Icc (g s) (g t) from ⟨hl.le,ht⟩)
    exact he _ hx hg
  apply mul_pos hl
  by_contra! ht
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc' hst hc (show 0 ∈ Icc (g t) (g s) from ⟨ht,hl.le⟩)
  exact he _ hx hg

theorem strength_pos (h : W.Valid f η) : 0 < W.strength f η := by
  obtain ⟨l,r,hl,_,hr,_,_,_,_,_,hp⟩ := h.2.2
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos
    (hp _ (.inl ⟨le_rfl,hl⟩)) (hp _ (.inr ⟨hr,le_rfl⟩))) _)

theorem Route.positive_empty (h : Route f η C s t []) (hp : Exterior f s t [] p)
    (hs : Mark i₀ (f s)) (hl : s ≤ 0) (hr : 0 ≤ t)
    (ha : ∀ x ∈ Icc s 0, Shows i₀ (f x)) (hb : ∀ x ∈ Icc 0 t, Shows i₁ (f x))
    (hz : Pass (fun v => 0 < coordinate i₀ v * coordinate i₁ v) (f 0)) :
    0 < compose f η p t [] s (axis i₀) i₁ := by
  have hu := exterior_nil.mp hp
  have hi := (hs.2 _ _ (h.order.start hp)).2.2
  rw [mul_comm] at hi
  have he := (hu.restrict (Icc_subset_Icc le_rfl hr)).oriented hl ha
  have hf := (hu.restrict (Icc_subset_Icc hl le_rfl)).oriented hr hb
  rw [h.entry hp,totalGain]
  exact mul_pos (scalar_pos p s t)
    (same_sign (same_sign hi he) (same_sign (hz.2 _ _ (hu.unit ⟨hl,hr⟩)) hf))

theorem Route.positive_single (h : Route f η C s t [W]) (hp : Exterior f s t [W] p)
    (hs : Mark i₀ (f s)) (hw : EqOn W.p (fun _ => coordinate i₀) (Icc W.a W.b))
    (ha : ∀ x ∈ Icc s W.a, Shows i₀ (f x)) (hb : ∀ x ∈ Icc W.b t, Shows i₁ (f x))
    (hz : Pass (fun v => 0 < coordinate i₀ v * coordinate i₁ v) (f W.b)) :
    0 < compose f η p t [W] s (axis i₀) i₁ := by
  obtain ⟨hu,hv⟩ := h.order.take hp
  obtain ⟨hl,hm,hr⟩ := h.order.cuts
  have hi := (hs.2 _ _ (h.order.start hp)).2.2
  rw [mul_comm] at hi
  have he := same_sign hi (hu.oriented hl.le ha)
  have hf := same_sign (hz.2 _ _ (h.cuts hp).2) ((exterior_nil.mp hv).oriented hr.le hb)
  have hd : 0 < coordinate i₁ (p t).r / coordinate i₀ (p W.b).r :=
    div_pos_iff.mpr (by rw [mul_comm] at hf; exact mul_pos_iff.mp hf)
  rw [h.entry hp,totalGain,totalGain,gain,hw (left_mem_Icc.mpr hm.le),hw (right_mem_Icc.mpr hm.le)]
  change 0 < lineGain p W.b t * (W.strength f η * coordinate i₀ (p W.a).r /
    coordinate i₀ (p W.b).r * lineGain p s W.a) * ((p s).l (axis i₀) * coordinate i₁ (p t).r)
  convert mul_pos (mul_pos (scalar_pos p W.b t) (mul_pos (strength_pos h.window.valid)
    (scalar_pos p s W.a))) (mul_pos he hd) using 1
  ring

end Window
end ReturnLaws
