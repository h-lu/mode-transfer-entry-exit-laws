module

public import Statement
public import Proofs.LateResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The horizontal correction on the incoming and outgoing intervals -/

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

namespace Response
variable (h : G.Response S V r T H K)
include h

theorem branch_integral :
    IntervalIntegrable (through G S V H (G.branch S)) volume S.D.P.b (S.D.X T) := by
  have hh := h.channel.strip
  have hi := hh.integral.add
    ((hh.cont.intervalIntegrable_of_Icc hh.right.le).const_mul (H+1))
  have hc : ContinuousOn (fun x => G.divided S V x (G.branch S x)) (Ioc S.D.P.b (S.D.X T)) :=
    fun _ hx => (h.rates.at_root hx).continuousWithinAt
  have hb (x) (hx : x ∈ Ioc S.D.P.b (S.D.X T)) :
      |G.divided S V x (G.branch S x)| ≤ K/(S.D.c/2) := by
    have hz := Ioc_subset_Icc_self hx
    have hd := hh.column x hz
    exact hd.upper (h.rates.vanish x hz) ⟨hh.positive x hx,hd.mem.2⟩ le_rfl
  apply IntervalIntegrable.congr _ (MovingInterval.product hh.right.le hc hb hi)
  rw [uIoc_of_le hh.right.le]
  intro x hx
  exact (through_eq G S V H ((hh.smooth _ hx).differentiableAt one_ne_zero)).symm

theorem combined (ht : t ∈ Icc 0 T) :
    (∫ x in S.left..S.D.X t, G.remaining S V H x) +
      ((∫ x in S.D.P.b..S.D.X t, through G S V H (G.branch S) x) +
        ∫ z in lifted H (G.branch S) (S.D.X t)..lifted H (G.level S) (S.D.X t),
          G.liftedRate S V H (S.D.X t) z) =
      G.L S V t := by
  have hi := h.channel.coord ht
  have he : EqOn (G.remaining S V H) (fun _ => 0) (uIcc S.left S.D.P.b) := by
    rw [uIcc_of_le h.channel.left.le]
    exact fun _ hx => h.remaining_zero hx
  have hl : IntervalIntegrable (G.remaining S V H) volume S.left S.D.P.b :=
    IntervalIntegrable.congr (he.symm.mono uIoc_subset_uIcc) intervalIntegrable_const
  have hm : uIcc S.D.P.b (S.D.X t) ⊆ uIcc S.D.P.b (S.D.X T) := by
    rw [uIcc_of_le hi.1,uIcc_of_le h.channel.right.le]
    exact Icc_subset_Icc_right hi.2
  have ha := h.rates.along_integrable.mono_set hm
  have hb := h.branch_integral.mono_set hm
  have hh : EqOn (G.remaining S V H) (fun x => G.along S V x -
      through G S V H (G.branch S) x) (uIoc S.D.P.b (S.D.X t)) := by
    rw [uIoc_of_le hi.1]
    exact fun _ hx => eq_sub_of_add_eq (h.remaining_plus (Ioc_subset_Ioc_right hi.2 hx))
  have hr : IntervalIntegrable (G.remaining S V H) volume S.D.P.b (S.D.X t) :=
    IntervalIntegrable.congr hh.symm (ha.sub hb)
  rw [vertical,← intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_congr he,intervalIntegral.integral_zero,zero_add,
    intervalIntegral.integral_congr_ae (Eventually.of_forall (fun _ hx => hh hx)),
    intervalIntegral.integral_sub ha hb,Graph.L]
  ring

theorem regular (ha : G.Traverse S r T H e d t)
    (hv : Expansion V 2 S.left (S.D.X T) r ρ C) (he : e ≤ ρ) :
    IntervalIntegrable (G.integrandDiff S V e d) volume S.left (S.D.X t) ∧
    IntervalIntegrable (G.residual S V H e d) volume S.left (S.D.X t) ∧
    IntervalIntegrable (through G S V H (S.m e d)) volume S.left (S.D.X t) := by
  suffices ∀ x ∈ Icc S.left (S.D.X t),
      ContinuousAt (G.integrandDiff S V e d) x ∧
      ContinuousAt (G.residual S V H e d) x ∧ ContinuousAt (through G S V H (S.m e d)) x by
    exact ⟨ContinuousOn.intervalIntegrable_of_Icc ha.span.le
      (fun _ hx => (this _ hx).1.continuousWithinAt),
      ContinuousOn.intervalIntegrable_of_Icc ha.span.le
        (fun _ hx => (this _ hx).2.1.continuousWithinAt),
      ContinuousOn.intervalIntegrable_of_Icc ha.span.le
        (fun _ hx => (this _ hx).2.2.continuousWithinAt)⟩
  intro x hx
  have hm := ha.bounded _ hx
  have hi := ha.within hx
  have hh := ha.regular x hx
  have hd := (continuousAt_id (x := x)).prodMk hh.continuousAt
  have hu := h.channel.column hi
  have hs := h.vanish _ hi
  have hk := Ioo_subset_Icc_self hm
  have hq := (h.joint hi (Ioo_subset_Ioc_self hm) (ha.barrier hx).le).tendsto.comp hd
  have hr := hv.slice_at ⟨ha.eps.le,he⟩ hi
    (Icc_subset_Icc_left (neg_nonpos.mpr hu.radius.le) hk)
  have hf := hr.continuousAt.tendsto.comp hd
  have hz := (hs.smooth _ hk).continuousAt.tendsto.comp hd
  have hb := (hs.smooth _ hu.mem).continuousAt.tendsto.comp
    ((continuousAt_id (x := x)).prodMk (h.channel.continuous _ hi))
  have hc := (hu.smooth _ hk).continuousAt.tendsto.comp hd
  have hg : ContinuousAt (G.drift S e d) x := by
    have hf' : ContinuousAt (fun y => G.f S 0 y (S.m e d y)) x := by
      have hp : ContinuousAt (fun y => G.coeff S 0 y (S.m e d y)) x := hc
      simp only [f,Graph.rate,ite_true]
      exact hh.continuousAt.mul ((h.channel.lam _ hi).continuousAt.add
        ((hh.continuousAt.pow _).mul hp))
    exact (cd_deriv (m := 0) hh (by simp)).continuousAt.sub (hf'.div_const e)
  have hres : ContinuousAt (G.residual S V H e d) x :=
    ((hf.sub hz).div_const e).sub (hq.mul (hg.add (continuousAt_const.mul hh.continuousAt)))
  have hu' : ContDiffAt ℝ 1 (lifted H (S.m e d)) x := by unfold lifted multiplier; fun_prop
  have hk' := (h.controlled_shot ha hx).1.tendsto.comp (continuousAt_id.prodMk hu'.continuousAt)
  exact ⟨hf.sub hb,hres,hk'.mul (cd_deriv (m := 0) hu' (by simp)).continuousAt⟩

theorem bound (hv : Expansion V 2 S.left (S.D.X T) r ρ C) (hC : 0 < C)
    (hB : ∀ x ∈ Icc S.left (S.D.X T), ∀ m ∈ Icc (-r) r, ‖first V x m‖ ≤ B)
    (ha : G.Traverse S r T H e d t) (he : e ≤ ρ) (he' : e ≤ 1)
    (hx : x ∈ Icc S.left (S.D.X t)) :
    |G.residual S V H e d x| ≤ C+B + K/(S.D.c/2)*(H*r + (H+1)*r) := by
  have hi := ha.within hx
  have hu := h.channel.column hi
  have hm := ha.bounded _ hx
  have hz : S.m e d x ∈ Icc (-r) r := ⟨(neg_nonpos.mpr hu.radius.le).trans hm.1.le,hm.2.le⟩
  have hh := hv.error ⟨ha.eps,he⟩ hi hz
  have hb := hB _ hi _ hz
  rw [Real.norm_eq_abs] at hb
  have hf := (abs_le.mp hb)
  have he'' := mul_le_of_le_one_right hC.le he'
  have hg := ha.error x hx
  have hH := h.channel.pos
  have hr := hu.radius
  have hp := h.pos
  rw [residual]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply abs_le.mpr
    constructor <;> linarith only [hf.1,hf.2,he'',(abs_le.mp hh).1,(abs_le.mp hh).2]
  rw [abs_mul]
  apply mul_le_mul (hu.upper (h.vanish _ hi) (Ioo_subset_Ioc_self hm) (ha.barrier hx).le)
    _ (abs_nonneg _) (div_nonneg hp.le (half_pos hu.pos).le)
  apply (abs_add_le _ _).trans
  rw [abs_of_pos (mul_pos (add_pos hH one_pos) hm.1)]
  exact add_le_add (hg.trans (mul_le_mul_of_nonneg_left hm.2.le hH.le))
    (mul_le_mul_of_nonneg_left hm.2.le (by positivity))

theorem horizontal_limit (hr : G.Run S r T H ε d₀ τ t) :
    Tendsto (fun i => ∫ x in S.left..S.D.X (τ i),
      G.residual S V H (ε i) (d₀ i) x) atTop
        (𝓝 (∫ x in S.left..S.D.X t, G.remaining S V H x)) := by
  obtain ⟨ρ,hρ,C,hC,hv⟩ := h.expansion
  obtain ⟨B,hB,hb⟩ := hv.lead_bound
  have hH := h.channel.pos
  have hi := h.channel.strip.shape.radius
  have hp := h.pos
  have hc := h.channel.strip.shape.pos
  have hm : 0 ≤ C+B + K/(S.D.c/2)*(H*r + (H+1)*r) := by positivity
  apply MovingInterval.limit (x := S.left) (y := S.D.X T)
    (F := fun i => G.residual S V H (ε i) (d₀ i))
    tendsto_const_nhds hr.stop (h.channel.span hr.time).le hm
  · have he := tendsto_nhds_of_tendsto_nhdsWithin hr.eps
    filter_upwards [hr.trajectory,he.eventually (gt_mem_nhds hρ),he.eventually
      (gt_mem_nhds zero_lt_one)] with i ha he' he''
    exact ⟨ha.span.le,Ioc_subset_Ioc_right ha.upto.2,(h.regular ha hv he'.le).2.1,
      fun _ hx => h.bound hv hC hb ha he'.le he''.le (Ioc_subset_Icc_self hx)⟩
  exact fun _ hx => h.residual_limit hr (Ioo_subset_Ico_self hx)

theorem integral_limit (hr : G.Run S r T H ε d₀ τ t) :
    Tendsto (fun i => (∫ x in S.left..S.D.X (τ i),
      G.integrandDiff S V (ε i) (d₀ i) x)/ε i) atTop (𝓝 (G.L S V t)) := by
  obtain ⟨ρ,hρ,C,_,hv⟩ := h.expansion
  have hh := (h.horizontal_limit hr).add (h.through_limit hr)
  rw [h.combined hr.time] at hh
  apply hh.congr'
  filter_upwards [hr.trajectory,
    (tendsto_nhds_of_tendsto_nhdsWithin hr.eps).eventually (gt_mem_nhds hρ)]
    with i hi he
  have hu := h.regular hi hv he.le
  rw [← intervalIntegral.integral_add hu.2.1 hu.2.2,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hi.span.le]
  exact fun _ hx => (hi.split V hx).symm

end Response
end Graph
end ReturnLaws
