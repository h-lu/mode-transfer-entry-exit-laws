module

public import Statement
public import Proofs.MassWide

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A one-sided switching argument on the entire interval of shooting heights -/

namespace Shot

structure Switch (U : Set ℝ) (P Q : ℝ → Prop) : Prop where
  interval : OrdConnected U
  below : ∀ x ∈ U, ¬P x → ∀ᶠ y in 𝓝 x, y ∈ U → ¬P y
  above : ∀ x ∈ U, P x → ¬Q x → ∀ᶠ y in 𝓝 x, y ∈ U → P y
  cross : ∀ x ∈ U, Q x → ∀ᶠ y in 𝓝 x, y ∈ U → (P y ↔ x ≤ y)

namespace Switch

variable {U : Set ℝ} {P Q : ℝ → Prop} {a b x y : ℝ} (h : Switch U P Q)
include h

theorem right (hx : x ∈ U) (hp : P x) : ∀ᶠ y in 𝓝 x, y ∈ U → x ≤ y → P y := by
  by_cases hq : Q x
  · filter_upwards [h.cross x hx hq] with y hy hu
    exact (hy hu).mpr
  filter_upwards [h.above x hx hp hq] with y hy hu _
  exact hy hu

theorem forward (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) (hp : P a) : P b := by
  by_contra hn
  let V := {x | x ∈ Icc a b ∧ ¬P x}
  have hv : V.Nonempty := ⟨b,right_mem_Icc.mpr hab,hn⟩
  have hl : BddBelow V := ⟨a,fun _ hx => hx.1.1⟩
  let c := sInf V
  have hc : c ∈ Icc a b := ⟨le_csInf hv fun _ hx => hx.1.1,csInf_le hl ⟨right_mem_Icc.mpr hab,hn⟩⟩
  have hi := h.interval.out ha hb
  have hu := hi hc
  by_cases hm : P c
  · have hf := mem_closure_iff_frequently.mp (csInf_mem_closure hv hl)
    obtain ⟨x,hx,hx'⟩ := (hf.and_eventually (h.right hu hm)).exists
    exact hx.2 (hx' (hi hx.1) (csInf_le hl hx))
  have hac : a < c := hc.1.lt_of_ne (fun he => hm (he ▸ hp))
  obtain ⟨x,hx,hg,hw⟩ := ((show ∀ᶠ x in 𝓝[<] c, x < c ∧ a < x ∧ (x ∈ U → ¬P x) from
    Eventually.and self_mem_nhdsWithin ((Eventually.and (lt_mem_nhds hac) (h.below c hu hm)).filter_mono
      nhdsWithin_le_nhds))).exists
  have ht : x ∈ Icc a b := ⟨hg.le,hx.le.trans hc.2⟩
  exact hx.not_ge (csInf_le hl ⟨ht,hw (hi ht)⟩)

theorem exists_cross (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) (hp : ¬P a) (hq : P b) :
    ∃ x ∈ Icc a b, Q x := by
  let V := {x | x ∈ Icc a b ∧ ¬P x}
  have hv : V.Nonempty := ⟨a,left_mem_Icc.mpr hab,hp⟩
  have hl : BddAbove V := ⟨b,fun _ hx => hx.1.2⟩
  let c := sSup V
  have hc : c ∈ Icc a b := ⟨le_csSup hl ⟨left_mem_Icc.mpr hab,hp⟩,csSup_le hv fun _ hx => hx.1.2⟩
  have hi := h.interval.out ha hb
  have hu := hi hc
  refine ⟨c,hc,?_⟩
  by_contra hn
  by_cases hm : P c
  · have hf := mem_closure_iff_frequently.mp (csSup_mem_closure hv hl)
    obtain ⟨x,hx,hx'⟩ := (hf.and_eventually (h.above c hu hm hn)).exists
    exact hx.2 (hx' (hi hx.1))
  have hcb : c < b := hc.2.lt_of_ne (fun he => hm (he.symm ▸ hq))
  obtain ⟨x,hx,hg,hw⟩ := ((show ∀ᶠ x in 𝓝[>] c, c < x ∧ x < b ∧ (x ∈ U → ¬P x) from
    Eventually.and self_mem_nhdsWithin ((Eventually.and (gt_mem_nhds hcb) (h.below c hu hm)).filter_mono
      nhdsWithin_le_nhds))).exists
  have ht : x ∈ Icc a b := ⟨hc.1.trans hx.le,hg.le⟩
  exact hx.not_ge (le_csSup hl ⟨ht,hw (hi ht)⟩)

theorem decide (hx : x ∈ U) (hq : Q x) (hy : y ∈ U) : P y ↔ x ≤ y := by
  have hc := h.cross _ hx hq
  have hp := (hc.self_of_nhds hx).mpr le_rfl
  refine ⟨fun hn => ?_,fun he => h.forward hx hy he hp⟩
  by_contra! hlt
  obtain ⟨z,hz,hg,hw⟩ := (show ∀ᶠ z in 𝓝[<] x, z < x ∧ y < z ∧ (z ∈ U → (P z ↔ x ≤ z)) from
    Eventually.and self_mem_nhdsWithin ((Eventually.and (lt_mem_nhds hlt) hc).filter_mono
      nhdsWithin_le_nhds)).exists
  have hu := h.interval.out hy hx (show z ∈ Icc y x from ⟨hg.le,hz.le⟩)
  exact hz.not_ge ((hw hu).mp (h.forward hy hu hg.le hn))

theorem unique (hx : x ∈ U) (hq : Q x) (hy : y ∈ U) (hr : Q y) : x = y :=
  le_antisymm ((h.decide hx hq hy).mp ((h.decide hy hr hy).mpr le_rfl))
    ((h.decide hy hr hx).mp ((h.decide hx hq hx).mpr le_rfl))

end Switch
end Shot
end ReturnLaws
