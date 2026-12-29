module

public import Statement
public import Proofs.ZeroLower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A sequence with limiting return at three -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

def observed (D : Oscillator) (j : ℤ) (x : ℂ) (t : ℝ) :=
  D.Y (parameters j x).1 (parameters j x).2 t

def returns (D : Oscillator) (j : ℤ) (x : ℂ) (t : ℝ) :=
  D.Hit (parameters j x).1 (parameters j x).2 t

theorem fixed_value (hD : D.Analytic) (x : ℂ) :
    Tendsto (fun j => part D j 1 x) atTop (𝓝 (lead D x)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [rem_small hD.holomorphic (show 0 < ‖x‖+1 by positivity) hδ] with j hj
  rw [dist_eq_norm,part_eq,add_sub_cancel_left]
  exact hj _ (by rw [mem_closedBall,dist_zero_right]; linarith)

theorem fixed_returns (hD : D.Analytic) (hw : D.Center w) (hx : dist x w = 1) :
    ∀ᶠ j : ℤ in atTop, ∃ t, returns D j x t := by
  have hx' : x ∈ closedBall w 1 := mem_closedBall.mpr hx.le
  have hst := in_strip (hx.trans_lt (by linarith only [Real.pi_gt_three]))
  obtain ⟨δ,hg⟩ := global hD hw
  obtain ⟨C,_,ξ,_,ht⟩ := hD.uniform
  filter_upwards [disk w,uniform_small w ht,
    uniform_small w (show Small (fun e => e < δ) from ScaleLimit.id_zero.eventually_lt_const hg.pos)]
    with j hd hu he
  have hq := (hd x hx').2.1
  apply ((hu _ hx' _ hq.2.1).1.2.2.2.2.2.1).mpr
  by_contra! hy
  have hh := hg.localize _ _ j x hst hq (he _ hx') (Or.inr hy.le)
  unfold width at hh; linarith

theorem norm_identity (hq : Coord j x e ν) (hn : D.scaled e ν 4 1 ≠ 0) :
    5 + ν^2 - 2*e*Real.log ‖D.scaled e ν 4 1‖ =
    9 + 2*(e*logScale e) + 2*x.re*e - 2*(e*Real.log ‖part D j 1 x‖) := by
  unfold part rescaled
  rw [hq.params]
  dsimp only
  have hp := one_div_pos.mpr hq.1
  rw [PiLp.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.log_mul (Real.sqrt_pos.mpr hp).ne' (norm_ne_zero_iff.mpr hn),Real.log_sqrt hp.le]
  have hh := hq.detuning
  unfold logScale at hh ⊢
  linarith only [hh]

theorem early (hD : D.Analytic) (hw : D.Center w) (hx : dist x w = 1) :
    ∃ X : ℤ → ℝ, Tendsto X atTop (𝓝 3) ∧ ∀ᶠ j in atTop, returns D j x (X j) := by
  let X := fun j => Classical.epsilon (returns D j x)
  have hX : ∀ᶠ j in atTop, returns D j x (X j) :=
    (fixed_returns hD hw hx).mono fun _ hj => Classical.epsilon_spec hj
  have hx' : x ∈ closedBall w 1 := mem_closedBall.mpr hx.le
  have hn : lead D x ≠ 0 := by
    rw [Ne,lead_zero hD hw (strip_le (in_strip (hx.trans_lt (by linarith [Real.pi_gt_three]))))]
    exact dist_pos.mp (by rw [hx]; norm_num)
  let E := fun j => (parameters j x).1
  have he : Tendsto E atTop (𝓝[>] 0) := to_zero (Eventually.of_forall (fun _ => hx'))
  have he' : Tendsto E atTop (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  let F := fun j => 9 + 2*(E j*logScale (E j)) + 2*x.re*E j -
    2*(E j*Real.log ‖part D j 1 x‖)
  have hf : Tendsto F atTop (𝓝 9) := by
    have hl := ((fixed_value hD x).norm.log (norm_ne_zero_iff.mpr hn))
    have h := ((((scale_log.comp he).const_mul 2).const_add 9).add
      (he'.const_mul (2*x.re))).sub ((he'.mul hl).const_mul 2)
    simpa only [Function.comp_apply,mul_zero,add_zero,zero_mul,sub_zero] using h
  obtain ⟨C,_,ξ,_,ht⟩ := hD.uniform
  have hb : ∀ᶠ j in atTop, 2 < X j ∧ |(X j)^2-F j| ≤ C*(E j)^2 := by
    filter_upwards [disk w,he.eventually ht,hX] with j hd hu hy
    have hq := (hd _ hx').2.1
    obtain ⟨hx₁,_,hv,hv',_⟩ := (hu _ hq.2.1).1.2.2.2.2.2.2.2 _ hy
    rw [norm_identity hq hv] at hv'
    exact ⟨hx₁,hv'⟩
  have herr := (he'.pow 2).const_mul C
  have hsq : Tendsto (fun j => (X j)^2) atTop (𝓝 9) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun j => (X j)^2)
      (by simpa using hf.sub herr) (by simpa using hf.add herr) ?_ ?_
    · filter_upwards [hb] with j hj
      linarith only [(abs_le.mp hj.2).1]
    · filter_upwards [hb] with j hj
      linarith only [(abs_le.mp hj.2).2]
  refine ⟨X,?_,hX⟩
  have h := hsq.sqrt
  rw [show Real.sqrt (9:ℝ) = 3 by norm_num] at h
  apply h.congr'
  filter_upwards [hb] with j hj
  exact Real.sqrt_sq (by linarith only [hj.1])

end Atlas
end Oscillator
end ReturnLaws
