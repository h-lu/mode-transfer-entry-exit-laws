module

public import Statement
public import Proofs.AiryAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One common geometric bound for all the moving half intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

/-- Eventual bounds in the constant allow the same choice on the two sides. -/
theorem compact_cap {T : Type} [TopologicalSpace T] {U : Set T} {f : T → ℝ}
    (hu : IsCompact U) (hf : ContinuousOn f U) :
    ∀ᶠ M : ℝ in atTop, ∀ p ∈ U, |f p| ≤ M := by
  obtain ⟨N,hn⟩ := hu.exists_bound_of_continuousOn hf
  exact (eventually_ge_atTop N).mono fun _ hm p hp => (hn p hp).trans hm

theorem compact_floor {T : Type} [TopologicalSpace T] {U : Set T} {f : T → ℝ}
    (hu : IsCompact U) (hf : ContinuousOn f U) (hp : ∀ t ∈ U, 0 < f t) :
    ∀ᶠ M : ℝ in atTop, ∀ p ∈ U, 1 ≤ M*f p := by
  filter_upwards [compact_cap hu (hf.inv₀ fun _ ht => (hp _ ht).ne')] with M hm p ht
  have hh := hm p ht
  rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (hp p ht)),← one_div] at hh
  exact (div_le_iff₀ (hp p ht)).mp hh

theorem joint_Q (S : Side a b 𝒦) : S.Joint Member.Q := by
  have hh := S.potential (by decide : 0 ≤ 3)
  simpa only [Member.zero_jet] using hh

theorem zeta_nonzero (hx : x ∈ S.span i) (he : x ≠ S.turn i) : S.zeta i x ≠ 0 := by
  have hs : S.σ ≠ 0 := by rcases S.sign with h|h <;> rw [h] <;> norm_num
  exact mul_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr he))
    (Real.rpow_pos_of_pos (S.mean_pos i _ hx) _).ne'

theorem fourth_zeta (hx : x ∈ S.span i) :
    fourth (S.zeta i x) = S.pref i x * fourth (i.Q x) := by
  apply (pow_left_inj₀ (fourth_nonneg _) (mul_nonneg (pref_pos hx).le (fourth_nonneg _))
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [fourth_pow,mul_pow,fourth_pow,zeta_potential hx,abs_mul,abs_of_pos (pow_pos (pref_pos hx) _)]

theorem end_cap [CompactSpace (Member a b 𝒦)] {w : (Member a b 𝒦) → ℝ} (hw : Continuous w)
    (hm : ∀ i, w i ∈ S.span i) (hn : ∀ i, w i ≠ S.turn i) :
    ∀ᶠ M : ℝ in atTop, ∀ i, 1 ≤ M*fourth (S.zeta i (w i)) := by
  have hc := S.zeta_joint
  unfold Joint at hc
  have ht := fourth_cts.comp_continuousOn (hc.comp
    (continuous_id'.prodMk hw).continuousOn (s := univ) (fun i _ => hm i))
  filter_upwards [compact_floor isCompact_univ ht
    (fun i _ => fourth_pos (zeta_nonzero (hm i) (hn i)))] with M hM i
  exact hM _ (mem_univ i)

structure Control (S : Side a b 𝒦) (i : (Member a b 𝒦)) (M : ℝ) : Prop where
  large : 1 ≤ M
  q : ∀ x ∈ S.span i, fourth (i.Q x) ≤ M
  minq : ∀ x ∈ S.span i, 1 ≤ M*S.quotient i x
  cap : ∀ x ∈ S.span i, S.pref i x ≤ M
  floor : ∀ x ∈ S.span i, 1 ≤ M*S.pref i x
  slope : ∀ x ∈ S.span i, |S.data.d i x| ≤ M
  curve : ∀ x ∈ S.span i, |S.data.dd i x| ≤ M
  left : 1 ≤ M*fourth (S.zeta i (S.start i))
  right : 1 ≤ M*fourth (S.zeta i (S.stop i))

theorem controls [CompactSpace (Member a b 𝒦)] (S : Side a b 𝒦) :
    ∀ᶠ M : ℝ in atTop, ∀ i, S.Control i M := by
  have hc := S.compact
  have hp := S.data.first.self
  have hq := S.quotientData.first.self
  filter_upwards [eventually_ge_atTop (1:ℝ),
    compact_cap hc (fourth_cts.comp_continuousOn S.joint_Q),
    compact_floor hc hq (fun p he => S.quotient_pos p.1 p.2 he),
    compact_cap hc hp,compact_floor hc hp (fun _ he => pref_pos he),
    compact_cap hc S.data.first.slope,compact_cap hc S.data.second.slope,
    end_cap S.cs S.first (fun i => (S.left i).ne),
    end_cap S.ct S.last (fun i => (S.right i).ne')] with M hM hh hu ha hb hd hf h₁ h₂ i
  exact ⟨hM,fun x hx => (le_abs_self _).trans (hh (i,x) hx),fun x hx => hu (i,x) hx,
    fun x hx => (le_abs_self _).trans (ha (i,x) hx),fun x hx => hb (i,x) hx,
    fun x hx => hd (i,x) hx,fun x hx => hf (i,x) hx,h₁ i,h₂ i⟩

end Side

end Airy
end ReturnLaws
