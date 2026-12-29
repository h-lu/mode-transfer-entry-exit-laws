module

public import Statement
public import Proofs.LateUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Local shape of the outgoing equilibrium branch -/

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

theorem branch_zero (G : Graph s) (S : Shot s) (hx : x ≤ S.D.P.b) :
    G.branch S x = 0 := by rw [branch,ite_eq_right hx.not_gt]

theorem unstable_zero (G : Graph s) (S : Shot s) (hx : x ≤ S.D.P.b) :
    G.unstable S x = 0 := by rw [unstable,ite_eq_right hx.not_gt]

theorem Root.vanish (h : G.Root S x m) : G.f S 0 x m = 0 := by
  rw [f_zero,show G.growth S x m = 0 from h.2.1,mul_zero]

theorem Root.balance (h : G.Root S x m) (hp : 0 < G.coeff S 0 x m) :
    |S.D.P.lam x| = m^S.D.p * G.coeff S 0 x m := by
  have he : S.D.P.lam x = -(m^S.D.p * G.coeff S 0 x m) := eq_neg_of_add_eq_zero_left h.2.1
  rw [he,abs_neg,abs_of_pos (mul_pos (pow_pos h.1 _) hp)]

structure Shape (G : Graph s) (S : Shot s) (r : ℝ) : Prop where
  stage : S.Stage
  even : Even S.D.n
  germ : G.Germ S
  positive : ∀ᶠ x in 𝓝 S.D.P.b, G.Positive S r x
  levels : ∀ᶠ x in 𝓝 S.D.P.b, G.Level S r x

namespace Shape
variable (h : G.Shape S r)
include h

theorem radius : 0 < r := h.positive.self_of_nhds.radius
theorem pos : 0 < S.D.c := h.positive.self_of_nhds.pos
theorem profile : ∃ U, Power.Profile S.D.P.b S.power (G.branch S) U :=
  (branch_profile h.stage h.even h.germ h.positive).1
theorem root : ∀ᶠ x in 𝓝[>] S.D.P.b, G.Root S x (G.branch S x) ∧ G.branch S x < r :=
  (branch_profile h.stage h.even h.germ h.positive).2

theorem at_base : ContinuousAt (G.branch S) S.D.P.b := by
  rw [continuousAt_iff_continuous_left_right,← continuousWithinAt_Ioi_iff_Ici]
  constructor
  · apply continuousWithinAt_const.congr (f := fun _ => (0:ℝ))
    · exact fun _ hx => branch_zero G S hx
    exact branch_zero G S le_rfl
  obtain ⟨U,hU⟩ := h.profile
  rw [ContinuousWithinAt,branch_zero G S le_rfl]
  exact hU.limit

theorem continuous : ∀ᶠ x in 𝓝 S.D.P.b, ContinuousAt (G.branch S) x := by
  obtain ⟨U,hU⟩ := h.profile
  filter_upwards [eventually_nhdsWithin_iff.mp hU.differentiable] with x hx
  rcases lt_trichotomy x S.D.P.b with hl|rfl|hr
  · apply continuousAt_const.congr_of_eventuallyEq (f := fun _ => (0:ℝ))
    filter_upwards [gt_mem_nhds hl] with y hy
    exact branch_zero G S hy.le
  · exact h.at_base
  exact (hx hr).continuousAt

theorem pair : Tendsto (fun x => (x,G.branch S x)) (𝓝 S.D.P.b) (𝓝 (S.D.P.b,0)) := by
  rw [← branch_zero G S (le_refl S.D.P.b)]
  exact continuousAt_id.prodMk h.at_base

theorem solution :
    ∀ᶠ x in 𝓝 S.D.P.b, G.f S 0 x (G.branch S x) = 0 ∧ G.branch S x ∈ Icc 0 r := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.root] with x hx
  rcases le_or_gt x S.D.P.b with hl|hr
  · simp [branch_zero G S hl,f,h.radius.le]
  exact ⟨(hx hr).1.vanish,(hx hr).1.1.le,(hx hr).2.le⟩

theorem field :
    ∀ᶠ x in 𝓝 S.D.P.b, S.D.field x (G.equilibrium S x) 0 = 0 ∧
      S.D.l₀ x (G.equilibrium S x) = G.branch S x := by
  filter_upwards [h.solution,h.pair.eventually h.germ.invariant] with x hx hi
  obtain ⟨_,hp,hf⟩ := hi
  simp only [dual,ite_true,zero_smul,hx.1,zero_add] at hp hf
  exact ⟨hf.symm,hp⟩

theorem unstable_eq :
    ∀ᶠ x in 𝓝 S.D.P.b,
      G.unstable S x = (G.branch S x)^S.D.p * G.strength S x (G.branch S x) := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.root,h.positive] with x hr hp
  rcases le_or_gt x S.D.P.b with hl|hx
  · rw [unstable_zero G S hl,branch_zero G S hl,zero_pow (by have := hp.order; omega),zero_mul]
  exact hp.unstable_eq hx (hr hx).1 (hr hx).2.le

theorem unstable_continuous : ∀ᶠ x in 𝓝 S.D.P.b, ContinuousAt (G.unstable S) x := by
  filter_upwards [h.unstable_eq.eventually_nhds,h.continuous,
    h.pair.eventually ((strength_smooth h.germ).eventually (by simp))] with x he hm hs
  have hh := hs.continuousAt.comp (f := fun x => (x,G.branch S x)) (continuousAt_id.prodMk hm)
  exact ((hm.pow S.D.p).mul hh).congr_of_eventuallyEq he

theorem level_continuous :
    ∀ᶠ x in 𝓝 S.D.P.b, ContDiffAt ℝ 2 (G.level S) x :=
  h.levels.eventually_nhds.mono fun _ hx => hx.self_of_nhds.regular h.stage.pos hx

theorem below : ∀ᶠ x in 𝓝 S.D.P.b, G.branch S x ≤ S.δ/8 ∧ G.branch S x < G.level S x := by
  have hu := h.pair.snd_nhds
  exact ((hu.eventually (gt_mem_nhds (show 0 < S.δ/8 by have := h.stage.pos; positivity))).mono
    (fun _ hx => hx.le)).and
    (hu.eventually_lt h.level_continuous.self_of_nhds.continuousAt.tendsto
      h.levels.self_of_nhds.pos)

theorem equilibrium : ∀ᶠ x in 𝓝[>] S.D.P.b, G.Equilibrium S r x := by
  filter_upwards [h.root,self_mem_nhdsWithin,h.positive.filter_mono nhdsWithin_le_nhds,
    h.field.filter_mono nhdsWithin_le_nhds,h.below.filter_mono nhdsWithin_le_nhds,
    (h.pair.eventually h.germ.spectrum).filter_mono nhdsWithin_le_nhds]
    with x hr hx hp hy hb hs
  change S.D.P.b < x at hx
  have hu := hp.unstable_pos hx hr.1 hr.2.le
  obtain ⟨hn,he,hl⟩ := hs hr.1.1 hr.1.vanish _ hu
    (show G.unstable S x = deriv (G.f S 0 x) (G.branch S x) by rw [unstable,ite_eq_left hx])
  exact ⟨hr.1,hr.2,hb.1,hb.2,hy.1,hy.2,fun _ => hp.unique ⟨hr.1.1,hr.2.le⟩ hr.1.2.1,
    hu,hn,he,hl,hp.unstable_h hx hr.1 hr.2.le⟩

theorem unique :
    ∃ ρ > 0, ∀ᶠ x in 𝓝[>] S.D.P.b, ‖G.equilibrium S x‖ < ρ ∧
      ∀ y : Vec s, ‖y‖ < ρ → S.D.field x y 0 = 0 → 0 < S.D.l₀ x y → y = G.equilibrium S x := by
  obtain ⟨ρ,hρ,hu⟩ := h.germ.small_equilibria h.radius
  have ht : Tendsto (G.equilibrium S) (𝓝 S.D.P.b) (𝓝 0) := by
    rw [← h.germ.axis.self_of_nhds]
    exact h.germ.graph.continuousAt.tendsto.comp h.pair
  have hn := ht.norm.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:Vec s)‖ < ρ))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h.root,hu.filter_mono nhdsWithin_le_nhds,h.positive.filter_mono nhdsWithin_le_nhds,
    hn.filter_mono nhdsWithin_le_nhds] with x hr hx hp hm
  exact ⟨hm,fun y hy hf => hp.physical_unique hr.1 hr.2.le (hx y hy hf)⟩

theorem coeff_limit :
    Tendsto (fun x => G.coeff S 0 x (G.branch S x)) (𝓝 S.D.P.b) (𝓝 S.D.c) := by
  rw [← h.germ.leading]
  exact h.germ.coefficient.continuousAt.tendsto.comp h.pair

theorem branch_limit :
    Tendsto (fun x => G.branch S x / (|S.D.P.lam x| / S.D.c)^(1/(S.D.p:ℝ)))
      (𝓝[>] S.D.P.b) (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x := S.D.c)).div h.coeff_limit h.pos.ne').rpow_const
    (p := (S.D.p:ℝ)⁻¹) (Or.inl (div_ne_zero h.pos.ne' h.pos.ne'))
  rw [div_self h.pos.ne',Real.one_rpow] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.root,h.positive.filter_mono nhdsWithin_le_nhds] with x hx hp
  have hc := hp.coeff_pos ⟨hx.1.1.le,hx.2.le⟩
  have hm := hx.1.1
  have hn := h.pos
  rw [hx.1.balance hc,one_div,Pi.div_apply,Real.div_rpow (by positivity) hn.le,
    Real.mul_rpow (by positivity) hc.le,Real.pow_rpow_inv_natCast hm.le
      (show S.D.p ≠ 0 by have := hp.order; omega),Real.div_rpow hn.le hc.le]
  field_simp

theorem eigen_limit :
    Tendsto (fun x => G.unstable S x / ((S.D.p:ℝ) * |S.D.P.lam x|))
      (𝓝[>] S.D.P.b) (𝓝 1) := by
  have hp : 0 < (S.D.p:ℝ) := Nat.cast_pos.mpr h.germ.admissible.order
  have hc := (mul_pos hp h.pos).ne'
  have hn := (strength_smooth h.germ).continuousAt.tendsto.comp h.pair
  rw [strength_value h.germ] at hn
  have hh := hn.div (h.coeff_limit.const_mul (S.D.p:ℝ)) hc
  rw [div_self hc] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.root,h.positive.filter_mono nhdsWithin_le_nhds,
    h.unstable_eq.filter_mono nhdsWithin_le_nhds] with x hx hq he
  have hm := hx.1.1
  have hv := hq.coeff_pos ⟨hm.le,hx.2.le⟩
  rw [hx.1.balance hv,he]
  simp only [Pi.div_apply,Function.comp_def]
  field_simp

end Shape
end Graph
end ReturnLaws
