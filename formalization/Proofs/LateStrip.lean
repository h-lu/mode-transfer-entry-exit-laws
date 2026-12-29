module

public import Statement
public import Proofs.LateRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Simultaneous control on the outgoing interval -/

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

theorem near_right {P : ℝ → Prop} {S : Shot s} (hs : S.Stage)
    (hp : ∀ᶠ x in 𝓝 S.D.P.b, P x) :
    Small fun T => ∀ x ∈ Icc S.D.P.b (S.D.X T), P x := by
  filter_upwards [hs.right_near (hp.filter_mono nhdsWithin_le_nhds)] with T hT x hx
  rcases hx.1.eq_or_lt with he|hl
  · exact he ▸ hp.self_of_nhds
  exact hT x ⟨hl,hx.2⟩

theorem Power.Profile.smooth_right {θ : ℝ} (h : Power.Profile b θ g U) :
    ∀ᶠ x in 𝓝[>] b, ContDiffAt ℝ 1 g x := by
  have he := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[>] b,
    g x = scaled b θ U x from h.eq)
  have hd := (tendsto b h.exponent).eventually (h.smooth.eventually (by simp))
  filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    hd.filter_mono nhdsWithin_le_nhds] with x hx hb hu
  have hp : ContDiffAt ℝ 1 (fun t => (t-b)^θ) x :=
    (contDiffAt_id.sub contDiffAt_const).rpow contDiffAt_const (sub_ne_zero.mpr
      (show b < x from hb).ne')
  apply (hp.mul (hu.comp x (f := arguments b θ) (contDiffAt_id.prodMk hp))).congr_of_eventuallyEq
  filter_upwards [hx,isOpen_Ioi.mem_nhds hb] with y hy hm
  exact hy hm

structure Strip (G : Graph s) (S : Shot s) (r T : ℝ) : Prop where
  shape : G.Shape S r
  pos : 0 < T
  le : T ≤ S.T₁
  column : ∀ x ∈ Icc S.D.P.b (S.D.X T), G.Column S r x
  levels : ∀ x ∈ Icc S.D.P.b (S.D.X T), G.Level S r x
  level : ∀ x ∈ Icc S.D.P.b (S.D.X T), ContDiffAt ℝ 2 (G.level S) x
  below : ∀ x ∈ Icc S.D.P.b (S.D.X T), G.branch S x < G.level S x
  branch : ∀ x ∈ Icc S.D.P.b (S.D.X T), ContinuousAt (G.branch S) x
  unstable : ∀ x ∈ Icc S.D.P.b (S.D.X T), ContinuousAt (G.unstable S) x
  lam : ∀ x ∈ Icc S.D.P.b (S.D.X T), ContDiffAt ℝ 2 S.D.P.lam x
  first_f : ∀ x ∈ Icc S.D.P.b (S.D.X T), ContinuousAt (lead (G.f S)) (x,G.branch S x)
  positive : ∀ x ∈ Ioc S.D.P.b (S.D.X T), 0 < G.branch S x
  smooth : ∀ x ∈ Ioc S.D.P.b (S.D.X T), ContDiffAt ℝ 1 (G.branch S) x
  increasing : ∀ x ∈ Ioc S.D.P.b (S.D.X T), 0 < deriv (G.branch S) x

theorem Shape.strips (h : G.Shape S r) : Small fun T => G.Strip S r T := by
  obtain ⟨U,hU⟩ := h.profile
  obtain ⟨C,hC,hb⟩ := hU.bounds
  obtain ⟨_,_,_,_,ha⟩ := h.germ.packet
  have hl := (h.germ.admissible.lam_smooth.of_le (m := 2) (by simp)).eventually (by simp)
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds h.stage.length),
    near_right h.stage h.columns,near_right h.stage h.levels,near_right h.stage h.level_continuous,
    near_right h.stage h.below,near_right h.stage h.continuous,near_right h.stage h.unstable_continuous,
    near_right h.stage hl,near_right h.stage (h.pair.eventually (slab_zero ha)),
    h.stage.right_near h.root,h.stage.right_near hU.smooth_right,h.stage.right_near hb]
    with T hT ht hc hh hv he hd hn hl hp hr hs hm
  refine ⟨h,hT,ht.le,hc,hh,hv,fun _ hx => (he _ hx).2,hd,hn,hl,
    fun _ hx => (hp _ hx).field.2.1.continuousAt,fun _ hx => (hr _ hx).1.1,hs,?_⟩
  intro x hx
  have hh := (hm x hx).2
  exact pos_of_mul_pos_right (hh.1.trans_le hh.2.1) hC.le

namespace Strip
variable (h : G.Strip S r T)
include h

theorem stage : S.Stage := h.shape.stage

theorem right : S.D.P.b < S.D.X T := h.stage.X_gt ⟨h.pos,h.le⟩

theorem time (ht : t ∈ Icc 0 T) : t ∈ Icc (-S.T₁) S.T₁ :=
  ⟨h.stage.zero_in.1.trans ht.1,ht.2.trans h.le⟩

theorem coord (ht : t ∈ Icc 0 T) : S.D.X t ∈ Icc S.D.P.b (S.D.X T) := by
  rw [← h.stage.coord.2.1]
  exact ⟨h.stage.mono.monotoneOn h.stage.zero_in (h.time ht) ht.1,
    h.stage.mono.monotoneOn (h.time ht) (h.time (right_mem_Icc.mpr h.pos.le)) ht.2⟩

theorem X_cont : ContinuousOn S.D.X (Icc 0 T) :=
  fun _ ht => (h.stage.coord.1.at_point (h.time ht)).continuousAt.continuousWithinAt

theorem cont : ContinuousOn (G.branch S) (Icc S.D.P.b (S.D.X T)) :=
  fun _ hx => (h.branch _ hx).continuousWithinAt

theorem mono : StrictMonoOn (G.branch S) (Icc S.D.P.b (S.D.X T)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  exact fun _ hx => h.increasing _ (Ioo_subset_Ioc_self hx)

theorem integral : IntervalIntegrable (deriv (G.branch S)) volume S.D.P.b (S.D.X T) :=
  MonotoneOn.intervalIntegrable_deriv (by rw [uIcc_of_le h.right.le]; exact h.mono.monotoneOn)

theorem field (hx : x ∈ Icc S.D.P.b (S.D.X T)) (hm : m ∈ Icc (0:ℝ) r) :
    ContDiffAt ℝ 2 (slice (G.f S) 0) (x,m) := by
  have hc := ((h.column _ hx).smooth _ hm).of_le (m := 2) (by norm_num)
  have hl := (h.lam _ hx).comp (x,m) (f := Prod.fst) contDiffAt_fst
  unfold slice f rate
  simp only [ite_true]
  exact contDiffAt_snd.mul (hl.add ((contDiffAt_snd.pow _).mul hc))

end Strip
end Graph
end ReturnLaws
