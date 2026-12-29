module

public import Statement
public import Proofs.ContactExclusion
public import Proofs.ContactLarge

@[expose] public section
noncomputable section

namespace ReturnLaws

/-- The terminal action coordinate, actual linear height, signed directions
and the alternative of exponential exclusion in Lemma 8.1. -/
theorem linearHeight : HeightSpec := by
  intro d n P h
  refine ⟨h.coordinates,h.linear,?_⟩
  intro δ hδ
  refine ⟨fun hc => ⟨h.height_log hc hδ,?_,?_⟩,fun hu _ hc => h.exclusion hu hδ hc⟩
  · exact fun _ ha _ hb j => h.directions hc ha hb j
  · exact fun _ hT ht j => h.height hc hδ hT ht j

/-- The full terminal decision, localization and signed contact laws of Theorem 8.2. -/
theorem linearContact : ContactSpec := by
  intro d n P h hc δ hδ
  filter_upwards [h.coordinates,ScaleLimit.pos] with T ht hT
  refine ⟨ht,?_,?_,fun _ hb => h.simple hc hδ hT ht hb,h.large_law hc hδ hT ht,
    fun _ hm L _ => h.small_law hc δ hT ht hm L,h.threshold_law hc hT ht⟩
  · obtain ⟨B,hB,ξ,hξ,h₁⟩ := h.decision hc hδ hT ht
    obtain ⟨K,_,h₂⟩ := h.localization hc δ hT ht
    exact ⟨max B K,hB.trans_le (le_max_left _ _),ξ,hξ,fun tol htol =>
      (h₁ _ (le_max_left _ _) tol htol).and (h₂ _ (le_max_right _ _))⟩
  intro L hL
  obtain ⟨B,hB,h₁⟩ := h.rescaling hc hδ hT ht hL
  obtain ⟨K,_,h₂⟩ := h.bands δ hL
  refine ⟨max B K,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁ _ (le_max_left _ _),ScaleLimit.pos] with e he he'
  exact ⟨he,h₂ _ (le_max_right _ _) _ he'⟩

end ReturnLaws
