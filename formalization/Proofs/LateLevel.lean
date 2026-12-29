module

public import Statement
public import Proofs.LateGerm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Existence and smoothness of the first positive frozen radius level -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}

def radial (G : Graph s) (x m : ℝ) := ‖G.Y 0 x m‖
def signedRadius (G : Graph s) (z : Plane) := z.2 * ‖factor (slice G.Y 0) z‖

theorem uniform_m {P : Plane → Prop} (h : ∀ᶠ q in 𝓝 (b,(0:ℝ)), P q) :
    Small fun r => ∀ᶠ x in 𝓝 b, ∀ m ∈ Icc (-r) r, P (x,m) := by
  rw [nhds_prod_eq] at h
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hv'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  rw [Real.closedBall_eq_Icc,zero_add,zero_sub] at hv'
  filter_upwards [ScaleLimit.id_zero.eventually (gt_mem_nhds hr)] with w hw
  filter_upwards [eventually_mem_set.mpr hu] with x hx m hm
  exact h ⟨hx,hv' (Icc_subset_Icc (neg_le_neg hw.le) hw.le hm)⟩

namespace Germ
variable (h : G.Germ S)
include h

theorem base_factor : factor (slice G.Y 0) (S.D.P.b,0) = S.D.r₀ S.D.P.b := by
  rw [factor_zero,← h.tangent.self_of_nhds]
  exact (jac_m (h.graph.differentiableAt (by simp))).deriv.symm

theorem norm_factor : ‖factor (slice G.Y 0) (S.D.P.b,0)‖ = 1 := by
  rw [h.base_factor,(h.admissible.unitLine h.admissible.regular.center).2]

theorem factor_nonzero : factor (slice G.Y 0) (S.D.P.b,0) ≠ 0 :=
  norm_pos_iff.mp (by rw [h.norm_factor]; norm_num)

theorem signed_smooth : ContDiffAt ℝ 1 G.signedRadius (S.D.P.b,0) :=
  contDiffAt_snd.mul ((factor_smooth (j := 1) h.graph).norm ℝ h.factor_nonzero)

theorem radial_eq : ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), 0 ≤ z.2 →
    G.radial z.1 z.2 = G.signedRadius z := by
  filter_upwards [factor_near (h.graph.of_le (by norm_num)),continuousAt_fst.eventually h.axis]
    with z he hz hm
  change z.2 • factor (slice G.Y 0) z = G.Y 0 z.1 z.2 - G.Y 0 z.1 0 at he
  rw [hz,sub_zero] at he
  rw [radial,← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,signedRadius]

theorem signed_unit : partial₂ G.signedRadius (S.D.P.b,0) = 1 := by
  have ha := ((factor_smooth (j := 1) h.graph).norm ℝ h.factor_nonzero).differentiableAt
    (by simp)
  have hd := (hasDerivAt_id' (0:ℝ)).fun_mul (partial_eq ha)
  rw [zero_mul,add_zero,h.norm_factor,one_mul] at hd
  exact (partial_eq (h.signed_smooth.differentiableAt one_ne_zero)).unique hd

theorem radial_deriv : ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), 0 < z.2 →
    1/2 ≤ deriv (G.radial z.1) z.2 := by
  have hh := (Surface.partial_smooth (j := 0) (show ContDiffAt ℝ (0+1:ℕ) G.signedRadius
    (S.D.P.b,0) from h.signed_smooth)).continuousAt
  filter_upwards [h.radial_eq.eventually_nhds,h.signed_smooth.eventually (by simp),
    hh.eventually (lt_mem_nhds (by rw [h.signed_unit]; norm_num :
      1/2 < partial₂ G.signedRadius (S.D.P.b,0)))] with ⟨x,m⟩ he hd ht hm
  have hu : G.radial x =ᶠ[𝓝 m] fun t => G.signedRadius (x,t) := by
    filter_upwards [((continuousAt_const (y := x)).prodMk (continuousAt_id (x := m))).eventually he,
      lt_mem_nhds hm] with t he' ht'
    exact he' ht'.le
  rw [hu.deriv_eq,(partial_eq (hd.differentiableAt one_ne_zero)).deriv]
  exact ht.le


theorem increasing : Small fun r => ∀ᶠ x in 𝓝 S.D.P.b, Scalar.Increasing (G.radial x) r ∧
    ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 2 (slice G.Y 0) (x,m) := by
  filter_upwards [uniform_m h.radial_deriv,uniform_m (h.graph.eventually (by simp)),
    ScaleLimit.pos] with r hr hh hp
  filter_upwards [hr,hh,h.axis] with x h₁ h₂ h₃
  have hs := Icc_subset_Icc_left (neg_nonpos.mpr hp.le) (b := r)
  refine ⟨⟨hp,by rw [radial,h₃,norm_zero],?_,fun m hm =>
    h₁ m (hs (Ioc_subset_Icc_self hm)) hm.1⟩,fun _ hm => h₂ _ (hs hm)⟩
  intro m hm
  exact ((((h₂ m (hs hm)).continuousAt).comp
    (f := fun y => (x,y)) (by fun_prop)).norm).continuousWithinAt

end Germ

theorem reaches_unique (h : G.Reaches S x a) (h' : G.Reaches S x b) : a = b := by
  rcases lt_trichotomy a b with ha|he|hb
  · exact False.elim ((h'.2.2 _ ⟨h.1.le,ha⟩).ne h.2.1)
  · exact he
  exact False.elim ((h.2.2 _ ⟨h'.1.le,hb⟩).ne h'.2.1)

theorem level_of_reaches (h : G.Reaches S x m) : G.level S x = m :=
  reaches_unique (Classical.epsilon_spec (show ∃ m, G.Reaches S x m from ⟨m,h⟩)) h

structure Level (G : Graph s) (S : Shot s) (r x : ℝ) : Prop where
  inc : Scalar.Increasing (G.radial x) r
  smooth : ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 2 (slice G.Y 0) (x,m)
  reaches : G.Reaches S x (G.level S x)
  lt : G.level S x < r

theorem level_of_increasing (h : Scalar.Increasing (G.radial x) r)
    (hc : ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 2 (slice G.Y 0) (x,m))
    (hd : 0 < S.δ) (hr : 2*S.δ < r) : G.Level S r x := by
  obtain ⟨m,hm,he⟩ := h.reaches hd hr
  have hv : G.Reaches S x m := by
    refine ⟨hm.1,he,?_⟩
    intro t ht
    exact (h.mono (show t ∈ Icc 0 r from ⟨ht.1,ht.2.le.trans hm.2.le⟩)
      (Ioo_subset_Icc_self hm) ht.2).trans_eq he
  constructor
  · exact h
  · exact hc
  · rwa [level_of_reaches hv]
  rw [level_of_reaches hv]
  exact hm.2


namespace Level
variable (h : G.Level S r x)
include h

theorem mem : G.level S x ∈ Icc 0 r := ⟨h.reaches.1.le,h.lt.le⟩
theorem pos : 0 < G.level S x := h.reaches.1
theorem norm : G.radial x (G.level S x) = S.δ := h.reaches.2.1
theorem slope : 0 < deriv (G.radial x) (G.level S x) :=
  lt_of_lt_of_le (by norm_num) (h.inc.lower _ ⟨h.pos,h.lt.le⟩)

theorem unique (hm : m ∈ Icc (0:ℝ) r) (hδ : G.radial x m = S.δ) :
    m = G.level S x := h.inc.mono.injOn hm h.mem (hδ.trans h.norm.symm)

theorem estimate (hm : m ∈ Icc (0:ℝ) r) :
    |m-G.level S x| ≤ 2*|G.radial x m - S.δ| := by
  simpa only [h.norm] using h.inc.inverse hm h.mem

theorem regular (hd : 0 < S.δ) (hh : ∀ᶠ y in 𝓝 x, G.Level S r y) :
    ContDiffAt ℝ 2 (G.level S) x := by
  have hn : slice G.Y 0 (x,G.level S x) ≠ 0 :=
    norm_pos_iff.mp (hd.trans_eq h.norm.symm)
  have hc : ContDiffAt ℝ 2 (fun z : Plane => G.radial z.1 z.2) (x,G.level S x) :=
    (h.smooth _ h.mem).norm ℝ hn
  apply Scalar.smooth (f := G.level S) (j := 2) hc (by decide) h.slope
  filter_upwards [continuousAt_fst.eventually hh,
    continuousAt_snd.eventually (Icc_mem_nhds h.pos h.lt)] with z hz hm he
  exact hz.unique hm (he.trans h.norm)

end Level

theorem levels (ha : S.D.Admissible S.fromU) (hδ : 0 < S.δ)
    (h : ∀ᶠ x in 𝓝 S.D.P.b, G.Level S r x) : Small fun T => G.Levels S r T := by
  filter_upwards [ha.near h.eventually_nhds] with T ht
  constructor
  · exact fun _ hx => ((ht _ hx).self_of_nhds.regular hδ (ht _ hx)).contDiffWithinAt
  intro x hx
  have hh := (ht _ hx).self_of_nhds
  exact ⟨hh.reaches,hh.lt,hh.slope,
    fun _ hm he => hh.unique (Ioc_subset_Icc_self hm) he⟩

end Graph
end ReturnLaws

