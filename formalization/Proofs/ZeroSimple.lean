module

public import Statement
public import Proofs.ZeroRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Simplicity for the actual, unscaled second component -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

def multiplier (D : Oscillator) (j : ℤ) (x : ℂ) :=
  let e := (parameters j x).1
  let ν := (parameters j x).2
  (-D.aStar)⁻¹ * ((Real.sqrt (1/e) : ℂ) *
    (exp (-phase (Oscillator.z ν 4)/e) * exp (-(-1+I*(1+ν))*((4:ℂ)+3)/e)))

theorem multiplied (D : Oscillator) (j : ℤ) (x : ℂ) :
    response D j x 1 = multiplier D j x * D.terminal j x := by
  simp only [response,rescaled,scaled,shifted,multiplier,terminal,PiLp.smul_apply,
    real_smul,smul_eq_mul,ofReal_ofNat,mul_assoc]

theorem multiplier_diff (hp : 0 < (parameters j x).1)
    (hs : ContDiffAt ℝ ∞ (parameters j) x) : DifferentiableAt ℝ (multiplier D j) x := by
  have hd := hs.differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun y => (parameters j y).1) x := hd.fst
  have he' : DifferentiableAt ℝ (fun y => ((parameters j y).1:ℂ)) x :=
    ofRealCLM.differentiableAt.comp x he
  have hv' : DifferentiableAt ℝ (fun y => ((parameters j y).2:ℂ)) x :=
    ofRealCLM.differentiableAt.comp x hd.snd
  have hr : DifferentiableAt ℝ (fun y => (Real.sqrt (1/(parameters j y).1):ℂ)) x :=
    by
      simp only [one_div]
      exact ofRealCLM.differentiableAt.comp x ((he.inv hp.ne').sqrt (inv_ne_zero hp.ne'))
  unfold multiplier phase Oscillator.z
  dsimp only
  simp only [div_eq_mul_inv] at hr ⊢
  fun_prop (disch := first | exact ofReal_ne_zero.mpr hp.ne' | norm_num)

theorem terminal_local (ha : D.aStar ≠ 0) (hp : 0 < (parameters j x).1)
    (hs : ContDiffAt ℝ ∞ (parameters j) x) :
    D.terminal j =ᶠ[𝓝 x] fun y => (multiplier D j y)⁻¹ * response D j y 1 := by
  filter_upwards [hs.continuousAt.fst.eventually (lt_mem_nhds hp)] with y hy
  have he := (Real.sqrt_pos.mpr (show 0 < (parameters j y).1 from hy)).ne'
  have hn : multiplier D j y ≠ 0 := by simp [multiplier,ha,he]
  rw [multiplied,inv_mul_cancel_left₀ hn]

theorem physical_simple (ha : D.aStar ≠ 0) (hq : 0 < (parameters j c).1)
    (hs : ContDiffAt ℝ ∞ (parameters j) c) (hd : ContDiffAt ℝ ∞ (response D j) c)
    (hr : Root (response D j) w c η) :
    D.terminal j c = 0 ∧ DifferentiableAt ℝ (D.terminal j) c ∧
      Function.Bijective (fderiv ℝ (D.terminal j) c) := by
  have hm := multiplier_diff (D := D) hq hs
  have hf := hd.differentiableAt (by simp)
  have he := terminal_local ha hq hs
  have hz : D.terminal j c = 0 := by rw [he.eq_of_nhds,hr.zero,mul_zero]
  have hn : multiplier D j c ≠ 0 := by simp [multiplier,ha,(Real.sqrt_pos.mpr hq).ne']
  have ht : DifferentiableAt ℝ (D.terminal j) c := by
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    exact (hm.inv hn).mul ((component 1).differentiableAt.comp c hf)
  have hh := (hm.hasFDerivAt.fun_mul ht.hasFDerivAt).fderiv
  rw [hz,zero_smul,add_zero,← funext (multiplied D j)] at hh
  have hi : (fderiv ℝ (D.terminal j) c).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change fderiv ℝ (D.terminal j) c u = 0 at hu
    apply hr.simple
    rw [← coord_deriv hf,hh,smul_apply,hu,smul_zero]
  have hi' := LinearMap.ker_eq_bot.mp hi
  exact ⟨hz,ht,hi',LinearMap.injective_iff_surjective.mp hi'⟩

end Atlas

theorem Test.zero_bound (h : D.Test e ν C ξ) (hz : D.Y e ν 4 1 = 0) :
    ‖D.Y e ν 4‖ ≤ C*Real.exp (-ξ/e) := by
  obtain ⟨ha,_,_,_,⟨Z,_,hu,hb⟩,_⟩ := h
  have hy : D.Mixed e ν (D.Y e ν) :=
    ⟨(ha (-3) (by constructor <;> norm_num) (pair 1 0)).2.1.subinterval
      (by norm_num) le_rfl,rfl,hz⟩
  have ht : (4:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  rw [hu _ hy ht]
  exact (hb 4 ht).1

end Oscillator
end ReturnLaws
