module

public import Statement
public import Proofs.LateCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Recovering a late hit from a positive vanishing height excess -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

def cost (S : Shot s) (T e t : ℝ) := -e * Real.log (S.delta T e t)

theorem cost_mono (h : S.Shooting T e) :
    StrictMonoOn (cost S T e) (Ico 0 T) := by
  intro t ht u hu hh
  have hl := Real.log_lt_log (h.delta_pos hu)
    (h.delta_anti (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hu) hh)
  exact mul_lt_mul_of_neg_left hl (neg_lt_zero.mpr h.pos)

structure Sequence (G : Graph s) (S : Shot s) (T C K : ℝ) (ε Δ τ : ℕ → ℝ) : Prop where
  asymptotic : G.Asymptotic S T C K
  eps : NullSeq ε
  positive : NullSeq Δ
  actual : ∀ᶠ i in atTop, τ i ∈ Ico 0 T ∧ S.delta T (ε i) (τ i) = Δ i

theorem Asymptotic.select (h : G.Asymptotic S T C K) (he : NullSeq ε)
    (hd : NullSeq (fun i => S.excess T (ε i) (d₀ i))) :
    ∃ τ, G.Sequence S T C K ε (fun i => S.excess T (ε i) (d₀ i)) τ ∧
      ∀ᶠ i in atTop, τ i ∈ Icc 0 T ∧ S.Hit (ε i) (d₀ i) (τ i) := by
  let τ := fun i => Classical.epsilon (fun t => t ∈ Icc 0 T ∧ S.target (ε i) t = d₀ i)
  obtain ⟨a,ha,hb⟩ := h.zero_delta
  have ht : ∀ᶠ i in atTop, τ i ∈ Ico 0 T ∧ S.target (ε i) (τ i) = d₀ i ∧
      S.Hit (ε i) (d₀ i) (τ i) := by
    filter_upwards [he.eventually h.bound,he.eventually hb,hd.eventually ScaleLimit.pos,
      (tendsto_nhds_of_tendsto_nhdsWithin hd).eventually (gt_mem_nhds ha)]
      with i hc hl hp hu
    have hs := hc.1
    have hv := hs.final_pos
    have hm : S.target (ε i) T < d₀ i := (one_lt_div hv).mp (sub_pos.mp hp)
    have hn : d₀ i ≤ S.target (ε i) 0 := by
      have hh : d₀ i / S.target (ε i) T - 1 ≤
          S.target (ε i) 0 / S.target (ε i) T - 1 := hu.le.trans hl
      exact (div_le_div_iff_of_pos_right hv).mp ((sub_le_sub_iff_right _).mp hh)
    have heq : τ i ∈ Icc 0 T ∧ S.target (ε i) (τ i) = d₀ i :=
      Classical.epsilon_spec (hs.covers ⟨hm.le,hn⟩)
    have hu' := hs.hit heq.1
    rw [heq.2] at hu'
    exact ⟨⟨heq.1.1,lt_of_le_of_ne heq.1.2 (by intro hx; rw [hx] at heq; exact hm.ne heq.2)⟩,
      heq.2,hu'⟩
  exact ⟨τ,⟨h,he,hd,ht.mono fun i hi => ⟨hi.1,by rw [delta,hi.2.1]⟩⟩,
    ht.mono fun _ hi => ⟨Ico_subset_Icc_self hi.1,hi.2.2⟩⟩

namespace Sequence
variable (h : G.Sequence S T C K ε Δ τ)
include h

theorem action : G.Action S T C := h.asymptotic.action
theorem coarse : ∀ᶠ i in atTop, G.Coarse S T (ε i) K := h.eps.eventually h.asymptotic.bound
theorem eps_pos : ∀ᶠ i in atTop, 0 < ε i := h.eps.eventually ScaleLimit.pos
theorem scaled (ht : t ∈ Ico (0:ℝ) T) :
    Tendsto (fun i => cost S T (ε i) t) atTop (𝓝 (G.I S t)) :=
  (h.asymptotic.fixed ht).comp h.eps

theorem above (ht : t ∈ Ico (0:ℝ) T)
    (hc : ∀ᶠ i in atTop, cost S T (ε i) t < -ε i*Real.log (Δ i)) :
    ∀ᶠ i in atTop, t < τ i := by
  filter_upwards [hc,h.coarse,h.actual] with i hi he hx
  apply (cost_mono he.1).lt_iff_lt ht hx.1 |>.mp
  rwa [cost,cost,hx.2]

theorem below (ht : t ∈ Ico (0:ℝ) T)
    (hc : ∀ᶠ i in atTop, -ε i*Real.log (Δ i) < cost S T (ε i) t) :
    ∀ᶠ i in atTop, τ i < t := by
  filter_upwards [hc,h.coarse,h.actual] with i hi he hx
  apply (cost_mono he.1).lt_iff_lt hx.1 ht |>.mp
  rwa [cost,cost,hx.2]

theorem infinite (hc : Tendsto (fun i => -ε i*Real.log (Δ i)) atTop atTop) :
    Tendsto τ atTop (𝓝 T) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    by_cases hh : 0 ≤ t
    · apply h.above ⟨hh,ht⟩
      filter_upwards [(h.scaled ⟨hh,ht⟩).eventually (gt_mem_nhds (lt_add_one _)),
        hc.eventually (eventually_ge_atTop (G.I S t+1))] with i hi hj
      exact hi.trans_le hj
    exact h.actual.mono fun _ hi => (lt_of_not_ge hh).trans_le hi.1.1
  intro t ht
  exact h.actual.mono fun _ hi => hi.1.2.trans ht

theorem finite (ha : 0 ≤ a) (hc : Tendsto (fun i => -ε i*Real.log (Δ i)) atTop (𝓝 a)) :
    ∃ u ∈ Icc 0 T, G.I S u = min a (G.I S T) ∧
      (∀ v ∈ Icc 0 T, G.I S v = min a (G.I S T) → v = u) ∧ Tendsto τ atTop (𝓝 u) := by
  have hT := right_mem_Icc.mpr h.action.pos.le
  have h₀ := left_mem_Icc.mpr h.action.pos.le
  have hl := h.action.mono.monotoneOn h₀ hT h.action.pos.le
  have hm : min a (G.I S T) ∈ Icc (G.I S 0) (G.I S T) :=
    ⟨le_min (h.action.zero.trans_le ha) hl,min_le_right _ _⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc h.action.pos.le h.action.continuous hm
  refine ⟨u,hu,he,fun _ hv he' => h.action.mono.injOn hv hu (he'.trans he.symm),
    tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro t ht
    by_cases hh : 0 ≤ t
    · have hi : t ∈ Ico 0 T := ⟨hh,ht.trans_le hu.2⟩
      have hu' := h.action.mono (Ico_subset_Icc_self hi) hu ht
      exact h.above hi ((h.scaled hi).eventually_lt hc
        (hu'.trans_le (he.trans_le (min_le_left _ _))))
    exact h.actual.mono fun _ hi => (lt_of_not_ge hh).trans_le hi.1.1
  intro t ht
  rcases lt_or_ge t T with hh|hh
  · have hi : t ∈ Ico 0 T := ⟨hu.1.trans ht.le,hh⟩
    have hu' := h.action.mono hu (Ico_subset_Icc_self hi) ht
    rw [he] at hu'
    have hx := h.action.mono (Ico_subset_Icc_self hi) hT hh
    have hx' := (min_lt_iff.mp hu').resolve_right hx.not_gt
    exact h.below hi (hc.eventually_lt (h.scaled hi) hx')
  exact h.actual.mono fun _ hi => hi.1.2.trans_le hh

theorem to_zero (hc : Tendsto (fun i => -ε i*Real.log (Δ i)) atTop (𝓝 0)) :
    Tendsto τ atTop (𝓝 0) := by
  obtain ⟨u,_,_,hu,ht⟩ := h.finite le_rfl hc
  have hi := left_mem_Icc.mpr h.action.pos.le
  have hh := h.action.mono.monotoneOn hi (right_mem_Icc.mpr h.action.pos.le) h.action.pos.le
  rw [h.action.zero] at hh
  rwa [hu 0 hi (h.action.zero.trans (min_eq_left hh).symm)]

end Sequence
end Graph
end ReturnLaws
