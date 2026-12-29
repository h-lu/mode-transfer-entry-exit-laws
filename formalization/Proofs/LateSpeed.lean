module

public import Statement
public import Proofs.LateShape

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Derivative of the action in the contact coordinate -/

namespace Shot.Stage
variable {s : ℕ} {S : Shot s} {t T x : ℝ} (h : S.Stage)
include h

theorem zero_in : (0:ℝ) ∈ Icc (-S.T₁) S.T₁ := ⟨neg_nonpos.mpr h.length.le,h.length.le⟩

theorem X_tendsto : Tendsto S.D.X (𝓝 0) (𝓝 S.D.P.b) := by
  rw [← h.coord.2.1]
  exact (h.coord.1.at_point h.zero_in).continuousAt

theorem X_gt (ht : t ∈ Ioc 0 S.T₁) : S.D.P.b < S.D.X t := by
  rw [← h.coord.2.1]
  exact h.mono h.zero_in ⟨h.zero_in.1.trans ht.1.le,ht.2⟩ ht.1

theorem X_right : Tendsto S.D.X (𝓝[>] 0) (𝓝[>] S.D.P.b) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h.X_tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds h.length)]
    with t ht ht'
  exact h.X_gt ⟨ht,ht'.le⟩

theorem right_near {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] S.D.P.b, P x) :
    Small fun T => ∀ x ∈ Ioc S.D.P.b (S.D.X T), P x := by
  filter_upwards [h.admissible.near (eventually_nhdsWithin_iff.mp hp),ScaleLimit.pos,
    ScaleLimit.id_zero.eventually (gt_mem_nhds h.length)] with T hT ht hl x hx
  have hb : S.D.X (-T) ≤ S.D.P.b := by
    rw [← h.coord.2.1]
    exact h.mono.monotoneOn ⟨neg_le_neg hl.le,(neg_nonpos.mpr ht.le).trans h.length.le⟩
      h.zero_in (neg_nonpos.mpr ht.le)
  exact hT _ ⟨hb.trans hx.1.le,hx.2⟩ hx.1

theorem X_lip :
    ∃ K > 0, ∀ t ∈ Icc 0 S.T₁, S.D.X t - S.D.P.b ≤ K*t := by
  obtain ⟨K,hK,hl⟩ := h.coord.lip
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro t ht
  have hh := hl t ⟨h.zero_in.1.trans ht.1,ht.2⟩ _ h.zero_in
  change |S.D.X t - S.D.X 0| ≤ K*|t-0| at hh
  rw [h.coord.2.1,sub_zero,abs_of_nonneg ht.1] at hh
  exact (le_abs_self _).trans hh

theorem rate_identity (hn : Even S.D.n) :
    ∀ᶠ t in 𝓝 0, S.D.P.lam (S.D.X t) * deriv S.D.X t =
      -((S.D.n:ℝ)*|S.D.α| * t^(S.D.n-1)) := by
  have hu := eventually_mem_set.mpr (Icc_mem_nhds (neg_lt_zero.mpr h.length) h.length)
  have he : S.D.P.S ∘ S.D.X =ᶠ[𝓝 0] fun t => S.D.α*t^S.D.n :=
    hu.mono fun _ ht => (h.coord.2.2.2.2 _ ht).2.2
  filter_upwards [he.eventuallyEq_nhds,hu] with t ht hv
  have hx : S.D.X t ∈ Ioo S.D.P.u S.D.P.v := h.coord.mem hv
  have hd := ((h.regular.data (Ioo_subset_Icc_self hx)).2.2).comp t
    ((h.coord.1.at_point hv).differentiableAt (by simp)).hasDerivAt
  have hr := (((hasDerivAt_id' t).pow S.D.n).const_mul S.D.α)
  rw [hd.unique (hr.congr_of_eventuallyEq ht),h.even_sign hn,abs_neg,abs_abs]
  ring

end Shot.Stage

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

theorem primitive_cont_near {f : ℝ → ℝ} (hf : ∀ᶠ x in 𝓝 b, ContinuousAt f x) :
    ∀ᶠ x in 𝓝 b, HasDerivAt (fun y => ∫ z in b..y, f z) (f x) x := by
  obtain ⟨u,v,hb,hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  have hh (x) (hx : x ∈ Ioo u v) : ContinuousAt f x := hc hx
  filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx
  have hi : ContinuousOn f (uIcc b x) :=
    fun _ ht => (hh _ (ordConnected_Ioo.uIcc_subset hb hx ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hh _ hx) (hh x hx)

namespace Shape
variable (h : G.Shape S r)
include h

theorem action_zero : G.I S 0 = 0 := by rw [I,h.stage.coord.2.1,intervalIntegral.integral_same]

theorem action_deriv :
    ∀ᶠ t in 𝓝 0, HasDerivAt (G.I S) (G.unstable S (S.D.X t) * deriv S.D.X t) t := by
  have hn := h.stage.length
  filter_upwards [h.stage.X_tendsto.eventually (primitive_cont_near h.unstable_continuous),
    Icc_mem_nhds (neg_lt_zero.mpr hn) hn] with t ht hu
  exact ht.comp t ((h.stage.coord.1.at_point hu).differentiableAt (by simp)).hasDerivAt

theorem force_continuous :
    ContinuousAt (fun z : Plane =>
      deriv (G.coeff S 0 z.1) z.2 / G.coeff S 0 z.1 z.2) (S.D.P.b,0) := by
  have hc := h.germ.coefficient
  have hv := (Surface.partial_smooth (j := 2) hc).continuousAt
  have he : ContinuousAt (fun z : Plane => deriv (G.coeff S 0 z.1) z.2) (S.D.P.b,0) := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [hc.eventually (by simp)] with ⟨x,m⟩ hx
    exact (partial_eq (hx.differentiableAt (by simp))).deriv
  exact he.div hc.continuousAt (h.germ.leading.trans_ne h.pos.ne')

omit h in
def adjust (G : Graph s) (S : Shot s) (x : ℝ) :=
  G.branch S x * (deriv (G.coeff S 0 x) (G.branch S x) / G.coeff S 0 x (G.branch S x))

theorem unstable_factor :
    ∀ᶠ x in 𝓝[>] S.D.P.b,
      G.unstable S x = -S.D.P.lam x * (S.D.p + adjust G S x) := by
  filter_upwards [h.root,h.unstable_eq.filter_mono nhdsWithin_le_nhds,
    h.positive.filter_mono nhdsWithin_le_nhds] with x hx hu hp
  have he := eq_neg_of_add_eq_zero_left hx.1.2.1
  have hc := hp.coeff_pos ⟨hx.1.1.le,hx.2.le⟩
  rw [hu,he,neg_neg,strength,adjust]
  field_simp

theorem adjust_bound :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), |adjust G S (S.D.X t)| ≤ C*t^S.power := by
  obtain ⟨U,hU⟩ := h.profile
  obtain ⟨A,hA,ha⟩ := hU.bounds
  obtain ⟨K,hK,hk⟩ := h.stage.X_lip
  let R := fun x => deriv (G.coeff S 0 x) (G.branch S x) / G.coeff S 0 x (G.branch S x)
  let B := |R S.D.P.b|+1
  have hB : 0 < B := by unfold B; positivity
  have hc : ContinuousAt R S.D.P.b := by
    have he : ContinuousAt (fun x => (x,G.branch S x)) S.D.P.b :=
      continuousAt_id.prodMk h.at_base
    apply ContinuousAt.comp (g := fun z : Plane => deriv (G.coeff S 0 z.1) z.2 /
      G.coeff S 0 z.1 z.2) (f := fun x => (x,G.branch S x)) _ he
    rw [branch_zero G S le_rfl]
    exact h.force_continuous
  have hb := hc.abs.eventually (gt_mem_nhds (show |R S.D.P.b| < B by unfold B; linarith))
  refine ⟨A*K^S.power*B,by positivity,?_⟩
  filter_upwards [h.stage.X_right.eventually h.root,h.stage.X_right.eventually ha,
    h.stage.X_right.eventually (hb.filter_mono nhdsWithin_le_nhds),ScaleLimit.pos,
    ScaleLimit.id_zero.eventually (gt_mem_nhds h.stage.length)] with t hr ht hu ht₀ ht₁
  have hh := h.stage.X_gt (show t ∈ Ioc 0 S.T₁ from ⟨ht₀,ht₁.le⟩)
  change |G.branch S (S.D.X t) * R (S.D.X t)| ≤ _
  rw [abs_mul,abs_of_pos hr.1.1]
  have hv := Real.rpow_le_rpow (sub_nonneg.mpr hh.le) (hk t ⟨ht₀.le,ht₁.le⟩)
    h.stage.power_pos.le
  rw [Real.mul_rpow hK.le ht₀.le] at hv
  refine (mul_le_mul (ht.1.2.2.trans (mul_le_mul_of_nonneg_left hv hA.le))
    hu.le (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem speed :
    ∃ C > 0, ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
      |deriv (G.I S) t - Shot.β S.D*(S.D.n:ℝ)*t^(S.D.n-1)| ≤
        C*t^(S.D.n-1)*t^S.power := by
  obtain ⟨K,hK,hk⟩ := h.adjust_bound
  let A := (S.D.n:ℝ)*|S.D.α|
  have hA : 0 < A := mul_pos h.stage.n_cast (abs_pos.mpr h.stage.α_ne)
  refine ⟨A*K,mul_pos hA hK,?_⟩
  filter_upwards [h.action_deriv,h.stage.rate_identity h.even,
    eventually_nhdsWithin_iff.mp hk,eventually_nhdsWithin_iff.mp
      (h.stage.X_right.eventually h.unstable_factor)] with t hd hl ht hu ht'
  rw [hd.deriv]
  rcases ht'.eq_or_lt with rfl|hp
  · have hn : S.D.n-1 ≠ 0 := by have := h.stage.regular.order; omega
    simp [h.stage.coord.2.1,unstable_zero G S le_rfl,zero_pow hn]
  rw [hu hp]
  have he : -S.D.P.lam (S.D.X t) * (S.D.p + adjust G S (S.D.X t)) * deriv S.D.X t -
      Shot.β S.D * (S.D.n:ℝ) * t^(S.D.n-1) =
      A*t^(S.D.n-1) * adjust G S (S.D.X t) := by
    unfold A Shot.β
    linear_combination -(S.D.p + adjust G S (S.D.X t))*hl
  rw [he,abs_mul,abs_of_pos (mul_pos hA (pow_pos hp _))]
  exact (mul_le_mul_of_nonneg_left (ht hp) (by positivity)).trans_eq (by ring)

end Shape
end Graph
end ReturnLaws
