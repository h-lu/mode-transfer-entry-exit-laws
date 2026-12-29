module

public import Statement
public import Proofs.ClockInterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## An integrable majorant for the outgoing logarithm -/

namespace Graph.MovingInterval

theorem dominated {a b c : ℝ} {f g : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {R : ℕ → ℝ}
    (hb : Tendsto R atTop (𝓝 b)) (hab : a ≤ b) (hac : a ≤ c)
    (hi : IntervalIntegrable g volume a c)
    (hs : ∀ᶠ i in atTop, R i ∈ Icc a c ∧ IntervalIntegrable (F i) volume a (R i) ∧
      ∀ z ∈ Ioc a (R i), |F i z| ≤ g z)
    (hc : ∀ z ∈ Ioo a b, Tendsto (fun i => F i z) atTop (𝓝 (f z))) :
    Tendsto (fun i => ∫ t in a..R i, F i t) atTop (𝓝 (∫ t in a..b, f t)) := by
  let B := (Ioc a c).indicator (fun z => |g z|)
  let H := fun i => (Ioc a (R i)).indicator (F i)
  have hB : Integrable B :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mp hi.abs).integrable_indicator
      measurableSet_Ioc
  have hH : ∀ᶠ i in atTop, Integrable (H i) := by
    filter_upwards [hs] with i hh
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.1).mp hh.2.1).integrable_indicator
      measurableSet_Ioc
  have hm : ∀ᶠ i in atTop, ∀ᵐ z ∂volume, ‖H i z‖ ≤ B z := by
    filter_upwards [hs] with i hh
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Ioc a (R i)
    · unfold H B
      rw [indicator_of_mem hz,Real.norm_eq_abs,indicator_of_mem (Ioc_subset_Ioc_right hh.1.2 hz)]
      exact (hh.2.2 _ hz).trans (le_abs_self _)
    unfold H B
    rw [indicator_of_notMem hz,norm_zero]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have he : ∀ᵐ z ∂volume, Tendsto (fun i => H i z) atTop (𝓝 ((Ioc a b).indicator f z)) := by
    filter_upwards [almost a,almost b] with z hz hz'
    exact pointwise tendsto_const_nhds hb hc hz hz'
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (hH.mono fun _ hh => hh.aestronglyMeasurable) hm hB he
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hab] at ht
  apply ht.congr'
  filter_upwards [hs] with i hh
  unfold H
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hh.1.1]

end Graph.MovingInterval

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}

def outgoing (P : Timer s) (S : Shot s) (G : Graph s) (e t x : ℝ) :=
  deriv (P.Q S G) x * logOut S e (S.target e t) x

def majorant (G : Graph s) (S : Shot s) (N A x : ℝ) :=
  N * (|Real.log (G.branch S x)| + A)

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem majorant_integrable (N A : ℝ) :
    IntervalIntegrable (majorant G S N A) volume S.D.P.b (S.D.X T) :=
  (h.branch_log.abs.add (intervalIntegrable_const (c := A))).const_mul N

theorem outgoing_bound (hw : Weight (P.Q S G) S.left (S.D.X T) N)
    (ht : S.Timing T e (S.target e t) C ξ K L B A)
    (hs : S.Hit e (S.target e t) t)
    (hv : G.Traverse S r T H e (S.target e t) t) (hx : x ∈ Ioc S.D.P.b (S.D.X t)) :
    |P.outgoing S G e t x| ≤ majorant G S N A x := by
  have hi : x ∈ Icc S.left (S.D.X t) := ⟨h.channel.left.le.trans hx.1.le,hx.2⟩
  have hp := h.strip.positive _ (Ioc_subset_Ioc_right hv.upto.2 hx)
  have hm := (ht.sample.density _ (.inl hs) _ hi).amplitude
  rw [outgoing,abs_mul]
  refine mul_le_mul (hw.derivative _ (hv.within hi)) ?_ (abs_nonneg _) hw.pos.le
  have ha := hv.barrier hi
  have hb := Real.log_le_log hp ha.le
  have hc := Real.log_nonpos hm.1.le hm.2
  obtain ⟨u,hu,rfl⟩ := h.stage.cover (h.full (hv.within hi))
  have hr := ht.modulation _ hu
  rw [log_out_coord h.stage ht.sample.ray ht.height hu hr.1]
  refine (abs_sub _ _).trans (add_le_add ?_ hr.2.2)
  rw [abs_of_nonpos hc,abs_of_nonpos (hb.trans hc)]
  exact neg_le_neg hb


theorem log_out_limit {d₀ : ℕ → ℝ} (he : NullSeq ε₀) (hu : u ∈ Icc 0 T)
    (hτ : Tendsto τ₀ atTop (𝓝 u)) (hi : ∀ᶠ i in atTop, τ₀ i ∈ Icc 0 T)
    (ha : ∀ᶠ i in atTop, ∃ C, S.Ray (ε₀ i) C ∧ 0 < d₀ i ∧
      0 < S.D.P.R S.D.n (ε₀ i) (τ₀ i))
    (hm : Tendsto (fun i => S.m (ε₀ i) (d₀ i) (S.D.X (τ₀ i))) atTop (𝓝 m))
    (hp : 0 < m) :
    Tendsto (fun i => logOut S (ε₀ i) (d₀ i) (S.D.X (τ₀ i))) atTop
      (𝓝 (Real.log m - ∫ z in S.D.P.b..S.D.X u, S.D.P.transport z)) := by
  have hr := (h.strip.R_limit he hu hτ).log (Real.exp_pos _).ne'
  rw [Contact.reference,Real.log_exp] at hr
  refine ((hm.log hp.ne').sub hr).congr' ?_
  filter_upwards [ha,hi] with i ha' hi'
  obtain ⟨_,hc,hd,hR⟩ := ha'
  exact (log_out_coord h.stage hc hd (h.strip.time hi') hR).symm

theorem outgoing_point (hh : G.HitSeq S r T H ε₀ τ₀ t)
    (hx : x ∈ Ioo S.D.P.b (S.D.X t)) :
    Tendsto (fun i => P.outgoing S G (ε₀ i) (τ₀ i) x) atTop (𝓝 (P.interior S G x)) := by
  have ht := hh.run.upto
  have hy := Ioc_subset_Ioc_right ht.2 (Ioo_subset_Ioc_self hx)
  have hz := h.strip.positive _ hy
  obtain ⟨u,hu,he⟩ := h.stage.coord.cover h.stage.zero_in
    (h.strip.time (right_mem_Icc.mpr h.strip.pos.le)) h.strip.pos.le
    (show x ∈ Icc (S.D.X 0) (S.D.X T) by rw [h.stage.coord.2.1]; exact Ioc_subset_Icc_self hy)
  change S.D.X u = x at he
  subst x
  have hm := hh.run.pointwise ⟨h.channel.left.le.trans hx.1.le,hx.2⟩
  obtain ⟨_,_,_,_,_,_,hh'⟩ := h.cases
  apply Tendsto.const_mul
  refine h.log_out_limit (τ₀ := fun _ => u) hh.eps hu tendsto_const_nhds
    (Eventually.of_forall fun _ => hu) ?_ hm hz
  filter_upwards [hh.eps.eventually hh',hh.range] with i hi ht'
  have hv := hi _ ht'
  have hr := hv.modulation _ (h.strip.time hu)
  exact ⟨_,hv.sample.ray,hv.height,hr.1⟩


theorem outgoing_limit (hp : S.D.p = 1) (hh : G.HitSeq S r T H ε₀ τ₀ t) :
    Tendsto (fun i => ∫ x in S.D.P.b..S.D.X (τ₀ i), P.outgoing S G (ε₀ i) (τ₀ i) x)
      atTop (𝓝 (∫ x in S.D.P.b..S.D.X t, P.interior S G x)) := by
  obtain ⟨N,hw⟩ := h.weight
  obtain ⟨_,_,_,_,_,A,hc⟩ := h.cases
  obtain ⟨_,_,_,_,ht⟩ := h.tracked.traces
  refine MovingInterval.dominated (R := fun i => S.D.X (τ₀ i)) hh.run.stop hh.run.upto.1
    h.channel.right.le (h.majorant_integrable N A) ?_ (fun _ hx => h.outgoing_point hh hx)
  filter_upwards [hh.range,hh.run.trajectory,hh.eps.eventually hc,hh.eps.eventually ht,
    hh.eps.eventually h.tracked.static.shooting] with i hi hv he hr hs
  have ha := h.strip.coord hi
  refine ⟨ha,?_,fun _ hx => h.outgoing_bound hw (he _ hi) (hs.hit hi) hv hx⟩
  apply ContinuousOn.intervalIntegrable_of_Icc ha.1
  have hq := hw.deriv_cont.mono (Icc_subset_Icc h.channel.left.le ha.2)
  exact hq.mul (show ContinuousOn (logOut S (ε₀ i) (S.target (ε₀ i) (τ₀ i))) _ from
    fun x hx => ((hr _ hi).log_out hp h.strip (hs.hit hi) hi hx).1.continuousAt.continuousWithinAt)

theorem log_final (hh : G.HitSeq S r T H ε₀ τ₀ t) :
    Tendsto (fun i => logOut S (ε₀ i) (AtHit S ε₀ τ₀ i) (S.D.X (τ₀ i))) atTop
      (𝓝 (Real.log (G.level S (S.D.X t)) - ∫ z in S.D.P.b..S.D.X t, S.D.P.transport z)) := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := h.cases
  refine h.log_out_limit hh.eps hh.time hh.tendsto hh.range ?_ hh.run.terminal
    (h.strip.levels _ hh.run.upto).pos
  filter_upwards [hh.eps.eventually hc,hh.range] with i hi ht
  have hv := hi _ ht
  exact ⟨_,hv.sample.ray,hv.height,(hv.modulation _ (h.strip.time ht)).1⟩

end Delay
end Timer
end ReturnLaws
