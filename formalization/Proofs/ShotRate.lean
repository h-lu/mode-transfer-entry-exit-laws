module

public import Statement
public import Proofs.ShotLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The physical linear rate and its small-parameter limit -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def drift (P : Contact d) (e x : ℝ) :=
  deriv (fun y => ‖P.scaled e y‖) x / ‖P.scaled e x‖

namespace Regular
variable (h : P.Regular n)
include h

theorem stationary : P.lam P.b = 0 := by
  rw [← (h.data h.center).2.2.deriv]
  simpa using h.zeros 1 (h.order)

theorem drift_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.drift P.transport x := by
  have hq := ((h.norm_close hc hx (j+1)).diff.pair (h.norm_close hc hx j)).map
    (H := fun z => z.1 / z.2) (contDiffAt_fst.div contDiffAt_snd (P.lift_pos _).ne')
  refine hq.congr (Eventually.of_forall fun z => rfl) ?_
  filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)] with y hy
  change deriv P.lift y / P.lift y = _
  rw [(h.lift_deriv hy).deriv,mul_div_cancel_left₀ _ (P.lift_pos _).ne']

theorem rate_eq (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) :
    ∀ᶠ z in tube x, P.linearRate z.1 z.2 = P.lam z.2 + z.1 * P.drift z.1 z.2 := by
  filter_upwards [h.positive hc hx,tube_pos x,Eventually.prod_inl hc.2.1 (𝓝 x),
    (h.norm_close hc hx 1).regular,Eventually.prod_inr
      (eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)) (𝓝[>] (0:ℝ))]
    with ⟨e,y⟩ hp he hd hf hy
  dsimp only at *
  have hder := (((h.data hy).2.2.div_const e).exp).fun_mul
    (((hf.differentiableAt (by simp)).hasDerivAt).const_mul |P.D e|)
  have hfn : (fun t => ‖P.Y e t‖) =
      (fun t => Real.exp (P.S t/e) * (|P.D e| * ‖P.scaled e t‖)) := by
    funext t
    rw [P.Y_norm,P.Z_norm hd]
  have hs := hp.1
  have hv := abs_pos.mpr hd
  rw [linearRate,drift,hfn,hder.deriv,P.Y_norm,P.Z_norm hd]
  field_simp


theorem rate_bound (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) :
    ∃ C > 0, ∀ᶠ z in tube x,
      |P.linearRate z.1 z.2 - P.lam z.2 - z.1*P.transport z.2| ≤ C*z.1^2 := by
  obtain ⟨C,hC,hb⟩ := tube_bound (h.drift_close hc hx 0).value
  refine ⟨C,hC,?_⟩
  filter_upwards [h.rate_eq hc hx,hb,tube_pos x] with z hz h₁ he
  rw [hz,add_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos he]
  rw [Real.norm_eq_abs] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ he.le).trans_eq (by ring)

theorem rate_limit (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) :
    Tendsto (fun z => P.linearRate z.1 z.2) (tube x) (𝓝 (P.lam x)) := by
  have hh : ContinuousAt P.lam x :=
    (h.lam_cont _ (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have he : Tendsto (fun z => z.1) (tube x) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hv := (hh.tendsto.comp tendsto_snd).add (he.mul (h.drift_close hc hx 0).limit)
  rw [zero_mul,add_zero] at hv
  exact hv.congr' ((h.rate_eq hc hx).mono fun _ ha => ha.symm)

end Regular
end Contact

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

theorem tendsto_apply {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α}
    {f : α → E →L[ℝ] F} {g : α → E} {B : E →L[ℝ] F} {z : E}
    (hf : Tendsto f l (𝓝 B)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun a => f a (g a)) l (𝓝 (B z)) := by
  have hv : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hv.tendsto (B,z)).comp (hf.prodMk_nhds hg)

namespace Admissible
variable (h : D.Admissible fromU)
include h

theorem regular : D.P.Regular D.n := h.1
theorem controlled : D.P.Controlled := h.2.1
theorem orient : |D.σ| = 1 := h.2.2.1
theorem sign : Small fun e => sgn (D.P.D e) = D.σ := h.2.2.2.1
theorem order : 1 ≤ D.p := h.2.2.2.2.1
theorem leading : D.c ≠ 0 := h.2.2.2.2.2.1
theorem localN : ∃ r > 0, D.Vanishes D.p (D.P.b-r) (D.P.b+r) := h.2.2.2.2.2.2.1
theorem fullN (hU : fromU = true) : D.Vanishes 1 D.P.u D.P.v := h.2.2.2.2.2.2.2 hU

theorem rate : Tendsto (fun z => D.P.linearRate z.1 z.2) (tube D.P.b) (𝓝 0) := by
  simpa only [h.regular.stationary] using h.regular.rate_limit h.controlled h.regular.span


theorem unit_limit : Tendsto (fun z => D.P.unit z.1 z.2) (tube D.P.b) (𝓝 (D.r₀ D.P.b)) := by
  refine (tendsto_const_nhds (x := D.σ) |>.smul
    (h.regular.dir_close h.controlled h.regular.span 0).limit).congr' ?_
  filter_upwards [Eventually.prod_inl h.sign (𝓝 D.P.b),Eventually.prod_inl h.controlled.2.1
    (𝓝 D.P.b)] with z ha hb
  rw [D.P.unit_eq hb,ha]

theorem dual_limit : Tendsto (fun z => D.P.dual z.1 z.2) (tube D.P.b) (𝓝 (D.l₀ D.P.b)) := by
  refine (tendsto_const_nhds (x := D.σ) |>.smul
    (h.regular.dual_close h.controlled h.regular.span 0).limit).congr' ?_
  filter_upwards [Eventually.prod_inl h.sign (𝓝 D.P.b),Eventually.prod_inl h.controlled.2.1
    (𝓝 D.P.b)] with z ha hb
  rw [D.P.dual_eq hb,ha]

theorem matrix_limit : Tendsto (fun z => D.P.A z.1 z.2) (tube D.P.b) (𝓝 (D.P.A 0 D.P.b)) :=
  (h.regular.matrix.at_point (x := (0,D.P.b)) ⟨rfl,h.regular.center⟩).continuousAt.tendsto.mono_left
    (tube_le _)

theorem homogeneous_limit : Tendsto (fun z => D.homogeneous z.2 (D.P.unit z.1 z.2) z.1)
    (tube D.P.b) (𝓝 (D.homogeneous D.P.b (D.r₀ D.P.b) 0)) := by
  obtain ⟨r,hr,hm⟩ := h.localN
  have hs := partialN (D := D) (x := D.P.b) (e := 0) (y := 0)
    (hm.1.at_point ⟨⟨by linarith,by linarith⟩,rfl,rfl⟩) (D.p+1)
  have ht : Tendsto (fun z => (z.2,(0 : Vec s),z.1)) (tube D.P.b) (𝓝 (D.P.b,0,(0:ℝ))) :=
    tendsto_snd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_fst.mono_right nhdsWithin_le_nhds))
  have hv : Tendsto (fun z => fun _ : Fin (D.p+1) => D.P.unit z.1 z.2)
      (tube D.P.b) (𝓝 (fun _ => D.r₀ D.P.b)) := tendsto_pi_nhds.mpr fun _ => h.unit_limit
  exact tendsto_const_nhds.smul ((hs.continuousAt.tendsto.comp ht).eval hv)

theorem projected_limit : Tendsto (fun z => D.projected z.1 z.2) (tube D.P.b) (𝓝 D.c) :=
  tendsto_apply h.dual_limit h.homogeneous_limit

theorem projected_close : ∀ᶠ z in tube D.P.b, |D.projected z.1 z.2 - D.c| ≤ |D.c|/4 := by
  have hc := abs_pos.mpr h.leading
  filter_upwards [h.projected_limit.eventually (Metric.ball_mem_nhds _ (show 0 < |D.c|/4 by
    positivity))] with z hz
  exact le_of_lt (by simpa only [Metric.mem_ball,Real.dist_eq] using hz)

theorem line : ∀ᶠ z in tube D.P.b, D.P.Line z.1 z.2 :=
  h.regular.line h.controlled h.regular.span


theorem eigen : EigenLine (D.P.A 0 D.P.b) 0 (D.r₀ D.P.b) (D.l₀ D.P.b) := by
  obtain ⟨hv,hl,hw⟩ := (h.regular.data h.regular.center).2.1.1
  rw [h.regular.stationary,zero_smul] at hv hl
  refine ⟨?_,?_,?_⟩
  · rw [r₀,map_smul,hv,smul_zero,zero_smul]
  · rw [l₀,ContinuousLinearMap.smul_comp,hl,smul_zero,zero_smul]
  · rw [l₀,r₀,smul_apply,map_smul,hw,smul_eq_mul,smul_eq_mul,mul_one,
      ← sq,← sq_abs,h.orient,one_pow]

theorem damper_limit :
    Tendsto (fun z => D.P.damper z.1 z.2) (tube D.P.b)
      (𝓝 (D.P.A 0 D.P.b - outer (D.r₀ D.P.b) (D.l₀ D.P.b))) := by
  have ha := (ContinuousLinearMap.smulRightL ℝ (Vec s) (Vec s)).continuous.tendsto
    (D.l₀ D.P.b) |>.comp h.dual_limit
  exact h.matrix_limit.sub (tendsto_apply ha h.unit_limit)

theorem stable : Below (D.P.A 0 D.P.b - outer (D.r₀ D.P.b) (D.l₀ D.P.b)) 0 := by
  have hm := (h.regular.data h.regular.center).1
  rw [h.regular.stationary] at hm
  have hv := hm.damped h.eigen
  rw [damp,show (0:ℝ) • (1 : Op s) = 0 by ext; simp,sub_zero] at hv
  exact hv

theorem turn_limit : Tendsto (fun z => D.P.A z.1 z.2 (D.P.unit z.1 z.2) -
    D.P.linearRate z.1 z.2 • D.P.unit z.1 z.2) (tube D.P.b) (𝓝 0) := by
  simpa only [h.eigen.1,zero_smul,sub_zero] using
    (tendsto_apply h.matrix_limit h.unit_limit).sub (h.rate.smul h.unit_limit)

end Admissible
end Feedback
end ReturnLaws
