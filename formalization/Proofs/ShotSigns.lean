module

public import Statement
public import Proofs.ShotFocus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exclusion for negative feedback and transversality for positive feedback -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem NoHit.before (h : S.NoHit e d u) (hs : S.Stage) (hu : u ∈ Icc (-S.T₁) S.T₁)
    (ht : S.Hit e d t) : u < t := by
  by_contra! hh
  have h₀ := hs.mono.monotoneOn (Ioc_subset_Icc_self ht.1) hu hh
  exact ht.size.not_lt (h.2.2.1 _ ⟨ht.ordered.le,h₀⟩)

theorem Hit.unique (h : S.Hit e d t) (hs : S.Stage) (hu : S.Hit e d u) : t = u := by
  rcases lt_trichotomy t u with hl|he|hr
  · have hh := hs.mono (Ioc_subset_Icc_self h.1) (Ioc_subset_Icc_self hu.1) hl
    exact False.elim (h.size.not_lt (hu.2.2.1.2.2 _ ⟨h.ordered.le,hh⟩))
  · exact he
  have hh := hs.mono (Ioc_subset_Icc_self hu.1) (Ioc_subset_Icc_self h.1) hr
  exact False.elim (hu.size.not_lt (h.2.2.1.2.2 _ ⟨hu.ordered.le,hh⟩))

theorem Core.signs (hc : S.Core e r K L H) (hi : S.Launch e d C ξ H)
    (hT : 0 < T) (ht : T < S.T₁/2) (hh : S.NoHit e d (-T))
    (hn : HitSmall S.D S.δ K L H η)
    (ho : ∀ t ∈ Icc (-T) T, S.Observation e t L η) :
    S.HitSigns T e d S.impactCost := by
  have hs := hc.stage
  have hx (t) (h₀ : t ∈ Icc (-T) T) (h₁ : S.Hit e d t) : S.Impact e d t :=
    (hc.segment (.inl h₁) hi.sharp).impact hs h₁ (ho _ h₀) hn
  refine ⟨hh,?_,fun _ t h₀ h₁ => ⟨(hx _ h₀ h₁).time,(hx _ h₀ h₁).input⟩⟩
  intro hn'
  have hl := hi.entrance.1
  have hu : T ∈ Icc (-S.T₁) S.T₁ := ⟨by linarith,by linarith⟩
  rcases hc.model.some.by_or_clear hs hl hu with ⟨t,ht',hy⟩|hz
  · have h₁ := hh.before hs (show -T ∈ Icc (-S.T₁) S.T₁ by constructor <;> linarith) hy
    exact False.elim (hn'.not_ge (hx _ ⟨h₁.le,ht'⟩ hy).sign.le)
  exact hz

structure Experiment (S : Shot s) (r K L H : ℝ) : Prop where
  equipped : S.Equipped r K L H
  route : ∃ R Q, S.Route R Q
  small : ∃ η, HitSmall S.D S.δ K L H η

theorem experiments (h : D.Admissible fromU) :
    Outer D fromU (fun S => ∃ r K L H, S.Experiment r K L H) := by
  obtain ⟨ρ,r,K,L,C,hr⟩ := h.region
  let H := allowanceCost K L D.p
  filter_upwards [bases hr] with T hT
  refine ⟨hT.1,hT.2.1,?_⟩
  filter_upwards [hT.2.2,small_radii h K L H] with δ hδ hs
  obtain ⟨R,Q,hb⟩ := hδ
  exact ⟨r,K,L,H,hb.equipped,⟨R,Q,hb.route⟩,hs⟩

theorem Experiment.signs (h : S.Experiment r K L H) :
    S.Inner fun T => ∀ ω₀, Allowance ω₀ → ∃ C > 0, Small fun e =>
      ∀ d, Wide ω₀ e d → S.HitSigns T e d C := by
  have hs := h.equipped.stage
  obtain ⟨R,Q,hr⟩ := h.route
  obtain ⟨η,hn⟩ := h.small
  filter_upwards [hs.observations hn.pos h.equipped.narrow.metric,ScaleLimit.pos,
    ScaleLimit.id_zero.eventually (gt_mem_nhds (half_pos hs.length))] with T ho hT ht
  refine ⟨ht,?_⟩
  intro ω₀ hω
  obtain ⟨C,_,ξ,_,hl⟩ := h.equipped.launch ω₀ hω
  have hx : -T ∈ Ico (-S.T₁) 0 := ⟨by linarith,by linarith⟩
  refine ⟨S.impactCost,S.cost_pos,?_⟩
  filter_upwards [ho,h.equipped.core,hl,hr.excludes hx hω] with e he hc hi hh
  exact fun d hd => hc.signs (hi d hd) hT ht (hh d hd) hn he

end Shot
end ReturnLaws
