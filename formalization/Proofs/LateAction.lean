module

public import Statement
public import Proofs.LateSpeed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The branch action and its uniform expansion -/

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
open Shot

structure Action (G : Graph s) (S : Shot s) (T C : ℝ) : Prop where
  stage : S.Stage
  pos : 0 < T
  le : T ≤ S.T₁
  constant : 0 < C
  zero : G.I S 0 = 0
  diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (G.I S) t
  speed : ∀ t ∈ Icc 0 T, |deriv (G.I S) t - Shot.β S.D*(S.D.n:ℝ)*t^(S.D.n-1)| ≤
    C*t^(S.D.n-1)*t^S.power
  small : C*T^S.power ≤ Shot.β S.D*(S.D.n:ℝ)/2

theorem Shape.actions (h : G.Shape S r) :
    ∃ C > 0, Small fun T => G.Action S T C := by
  obtain ⟨C,hC,hv⟩ := h.speed
  have ht := (Real.continuous_rpow_const h.stage.power_pos.le).tendsto 0
  rw [Real.zero_rpow h.stage.power_pos.ne'] at ht
  have hm := (ht.const_mul C).eventually (gt_mem_nhds
    (show C*0 < Shot.β S.D * (S.D.n:ℝ)/2 by
      rw [mul_zero]
      exact half_pos (mul_pos h.stage.β_pos h.stage.n_cast)))
  refine ⟨C,hC,?_⟩
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds h.stage.length),
    short_center (h.action_deriv.and hv),hm.filter_mono nhdsWithin_le_nhds] with T hT hl hs hb
  have hi : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc_left (neg_nonpos.mpr hT.le)
  exact ⟨h.stage,hT,hl.le,hC,h.action_zero,fun _ hx => (hs _ (hi hx)).1.differentiableAt,
    fun _ hx => (hs _ (hi hx)).2 hx.1,hb.le⟩

namespace Action
variable (h : G.Action S T C)
include h

theorem continuous : ContinuousOn (G.I S) (Icc 0 T) :=
  fun _ ht => (h.diff _ ht).continuousAt.continuousWithinAt

theorem slope (ht : t ∈ Icc 0 T) :
    Shot.β S.D / 2 * ((S.D.n:ℝ)*t^(S.D.n-1)) ≤ deriv (G.I S) t ∧
    deriv (G.I S) t ≤ 2*Shot.β S.D * ((S.D.n:ℝ)*t^(S.D.n-1)) := by
  have hv := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 h.stage.power_pos.le)
    h.constant.le
  have hb := mul_le_mul_of_nonneg_right (hv.trans h.small) (pow_nonneg ht.1 (S.D.n-1))
  have hp := mul_nonneg (mul_pos h.stage.β_pos h.stage.n_cast).le (pow_nonneg ht.1 (S.D.n-1))
  obtain ⟨hl,hu⟩ := abs_le.mp (h.speed _ ht)
  constructor <;> linarith

theorem mono : StrictMonoOn (G.I S) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
  rw [interior_Icc]
  intro t ht
  exact (mul_pos (half_pos h.stage.β_pos) (mul_pos h.stage.n_cast (pow_pos ht.1 _))).trans_le
    (h.slope (Ioo_subset_Icc_self ht)).1

theorem deviation (ht : t ∈ Icc 0 T) (K : ℝ) :
    HasDerivAt (fun t => G.I S t - K*t^S.D.n)
      (deriv (G.I S) t - K*((S.D.n:ℝ)*t^(S.D.n-1))) t := by
  simpa only [Pi.pow_apply,mul_one] using!
    (h.diff _ ht).hasDerivAt.sub (((hasDerivAt_id' t).pow S.D.n).const_mul K)

theorem expansion (ht : t ∈ Icc 0 T) :
    |G.I S t - Shot.β S.D*t^S.D.n| ≤ C*t^S.D.n*t^S.power := by
  let f := fun x => G.I S x - Shot.β S.D*x^S.D.n
  have hin : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd (x) (hx : x ∈ Icc 0 t) : DifferentiableAt ℝ f x :=
    (h.deviation (hin hx) _).differentiableAt
  have hb (x) (hx : x ∈ Icc 0 t) : ‖deriv f x‖ ≤ C*t^(S.D.n-1)*t^S.power := by
    rw [Real.norm_eq_abs,show deriv f x = _ from (h.deviation (hin hx) (Shot.β S.D)).deriv,
      ← mul_assoc]
    have hC := h.constant
    exact (h.speed _ (hin hx)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) hC.le)
      (Real.rpow_le_rpow hx.1 hx.2 h.stage.power_pos.le)
      (Real.rpow_nonneg hx.1 _) (mul_nonneg hC.le (pow_nonneg ht.1 _)))
  have he := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simp only [Real.norm_eq_abs,f,h.zero,zero_pow h.stage.n_pos.ne',mul_zero,sub_zero,
    abs_of_nonneg ht.1] at he
  refine he.trans_eq ?_
  rw [mul_right_comm, mul_assoc C,← pow_succ,h.stage.succ]

theorem diff_bounds (hu : u ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hut : u ≤ t) :
    Shot.β S.D / 2 * (t^S.D.n-u^S.D.n) ≤ G.I S t - G.I S u ∧
    G.I S t - G.I S u ≤ 2 * Shot.β S.D * (t^S.D.n-u^S.D.n) := by
  have hd (K : ℝ) : DifferentiableOn ℝ (fun x => G.I S x - K*x^S.D.n) (Icc 0 T) :=
    fun _ hx => (h.deviation hx K).differentiableAt.differentiableWithinAt
  have hl := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hd (Shot.β S.D/2)).continuousOn
    ((hd _).mono interior_subset) fun x hx => by
      rw [(h.deviation (interior_subset hx) _).deriv]
      exact sub_nonneg.mpr (h.slope (interior_subset hx)).1
  have hh := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hd (2*Shot.β S.D)).continuousOn
    ((hd _).mono interior_subset) fun x hx => by
      rw [(h.deviation (interior_subset hx) _).deriv]
      exact sub_nonpos.mpr (h.slope (interior_subset hx)).2
  constructor
  · linarith [hl hu ht hut]
  linarith [hh hu ht hut]

end Action

theorem Shape.branch (h : G.Shape S r) :
    Small fun T => G.Branch S r T := by
  obtain ⟨C,hC,ha⟩ := h.actions
  obtain ⟨ρ,hρ,hu⟩ := h.unique
  obtain ⟨U,hU⟩ := h.profile
  obtain ⟨B,hB,hb⟩ := hU.bounds
  filter_upwards [ha,h.stage.right_near
    (h.equilibrium.and (hU.differentiable.and (hb.and hu))),
    h.stage.admissible.near (h.continuous.and h.unstable_continuous)]
    with T hT hm hc
  have h₀ := h.stage.zero_in
  have ht : S.D.X (-T) ≤ S.D.P.b := by
    rw [← h.stage.coord.2.1]
    exact h.stage.mono.monotoneOn
      ⟨neg_le_neg hT.le,(neg_nonpos.mpr hT.pos.le).trans h.stage.length.le⟩ h₀
      (neg_nonpos.mpr hT.pos.le)
  have hi : Icc S.D.P.b (S.D.X T) ⊆ Icc (S.D.X (-T)) (S.D.X T) := Icc_subset_Icc_left ht
  refine ⟨fun _ hx => (hc _ (hi hx)).1.continuousWithinAt,
    fun _ hx => (hc _ (hi hx)).2.continuousWithinAt,h.branch_limit,h.eigen_limit,
    hT.zero,hT.mono,hT.continuous,max C B,lt_max_of_lt_left hC,ρ,hρ,?_,?_⟩
  · intro x hx
    obtain ⟨he,hd,⟨hv,hw⟩,hu'⟩ := hm x hx
    exact ⟨he,hd,hv.enlarge hB (le_max_right _ _),hw.enlarge hB (le_max_right _ _),hu'⟩
  intro t ht
  exact (hT.expansion ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))
    (Real.rpow_nonneg ht.1 _))

end Graph
end ReturnLaws
