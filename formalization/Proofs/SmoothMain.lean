module

public import Statement
public import Proofs.SmoothFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The response to the oscillatory term is the finite Gaussian mass -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
variable {d : ℂ}

def gaussianStep (p : ℂ) (t : ℝ) := exp (-p*((t:ℂ)^2/2))

theorem leading_step (hp : p = 1/(e:ℂ)+d) (q : ℂ) (t : ℝ) :
    weight e t * ((model p q).twist d d 0).C t -
      weight e t * ((model p 0).twist d d 0).C t = q * gaussianStep p t := by
  simp only [twist,model,ofReal_re,zero_mul,add_zero,one_mul]
  have heq : weight e t * exp (-I*p*t) * exp (-gauge d d 0 t) = gaussianStep p t := by
    rw [weight,← exp_add,← exp_add,gaussianStep,hp]
    congr 1
    unfold gauge f
    ring
  rw [← heq]
  ring

theorem small_exp (z : ℂ) (hz : ‖z‖ ≤ 25) :
    ‖exp z - 1‖ ≤ (Real.exp 25+2)*‖z‖ := by
  rcases le_total ‖z‖ 1 with h|h
  · exact (norm_exp_sub_one_le h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos _).le) (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [norm_exp,norm_one]
  exact (add_le_add (Real.exp_le_exp.mpr ((re_le_norm z).trans hz))
    (show (1:ℝ) ≤ 2 by norm_num)).trans (le_mul_of_one_le_right (by positivity) h)

theorem gaussian_shift (he : 0 < e) (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1)
    (ht : t ∈ J) :
    ‖gaussianStep p t - (φ (t/Real.sqrt e):ℂ)‖ ≤ (Real.exp 25+2)*e := by
  let z := -d * ((t:ℂ)^2/2)
  have hz : ‖z‖ ≤ t^2/2 := by
    simp only [z,norm_mul,norm_neg,norm_div,norm_pow,norm_real,Real.norm_eq_abs,sq_abs]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_of_le_one_left (by positivity) hd
  have heq : gaussianStep p t = (φ (t/Real.sqrt e):ℂ) * exp z := by
    rw [← atten_real he,atten,gaussianStep,hp,← exp_add]
    congr 1
    unfold phase z
    ring
  rw [heq,← mul_sub_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (pos _),← weight_norm he]
  have h₀ := small_exp z (hz.trans (by nlinarith [ht.1,ht.2]))
  have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ Real.exp 25+2 by positivity)
  apply (mul_le_mul_of_nonneg_left (h₀.trans h₁) (norm_nonneg (weight e t))).trans
  linarith only [mul_le_mul_of_nonneg_left (envelope he t) (show 0 ≤ Real.exp 25+2 by positivity)]

theorem gaussian_truncated (r : RootRegime e) (hh : Real.sqrt e ≤ 1/2) :
    ‖(∫ t in (-2:ℝ)..5, (φ (t/Real.sqrt e):ℂ)) - (Real.sqrt e*N:ℝ)‖ ≤ 32*e := by
  have hr := r.root
  have h₀ : Cut (Real.sqrt e) 0 (-2/Real.sqrt e) (5/Real.sqrt e) :=
    ⟨hr,hh,by rw [abs_zero]; positivity,by rw [← neg_div]; gcongr; norm_num,
      by gcongr; norm_num⟩
  have hi := h₀.normal_mass
  rw [add_zero,add_zero,Real.sq_sqrt r.pos.le] at hi
  rw [intervalIntegral.integral_ofReal,← ofReal_sub,norm_real,Real.norm_eq_abs,
    intervalIntegral.integral_comp_div φ hr.ne',smul_eq_mul,← mul_sub,abs_mul,abs_of_pos hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) r.small).trans hi

def gaussianK := 7*(Real.exp 25+2)+32

theorem gaussian_integral (r : RootRegime e) (hh : Real.sqrt e ≤ 1/2)
    (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) :
    ‖(∫ t in (-2:ℝ)..5, gaussianStep p t) - (Real.sqrt e*N:ℝ)‖ ≤ gaussianK*e := by
  have hf : Continuous (gaussianStep p) := by unfold gaussianStep; fun_prop
  have hg : Continuous (fun t : ℝ => (φ (t/Real.sqrt e):ℂ)) := continuous_ofReal.comp (cont.comp (continuous_id'.div_const (Real.sqrt e)))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in (-2:ℝ)..5, (φ (t/Real.sqrt e):ℂ)) _).trans
  unfold gaussianK
  rw [add_mul]
  refine add_le_add ?_ (gaussian_truncated r hh)
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := (Real.exp 25+2)*e)
    (fun t ht => gaussian_shift r.pos hp hd (by
      rw [uIoc_of_le (by norm_num : (-2:ℝ) ≤ 5)] at ht
      exact Ioc_subset_Icc_self ht))).trans
  exact le_of_eq (by norm_num; ring)

def responseK := 60*sliceK^3*N^2
def defectK := responseK+responseK+2*gaussianK

theorem defectK_pos : 0 < defectK := by
  have := N_pos
  have := sliceK_pos
  unfold defectK responseK gaussianK
  positivity

def firstStep (e : ℝ) (p q d : ℂ) (t : ℝ) := weight e t * ((model p q).twist d d 0).C t

structure SmallStep (e : ℝ) : Prop extends RootRegime e where
  half : Real.sqrt e ≤ 1/2
  size : 10*sliceK^2*N*Real.sqrt e ≤ 1

theorem small_step : Small SmallStep := by
  filter_upwards [root_regime,(length_small 1).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    ((length_small 1).const_mul (10*sliceK^2*N)).eventually_lt_const
      (show 10*sliceK^2*N*0 < 1 by simp)] with e hr hh ht
  simp only [root_scale] at hh ht
  exact ⟨hr,hh.le,ht.le⟩

theorem SmallStep.first (r : SmallStep e) (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) (hq : ‖q‖ ≤ 2) :
    ‖raw p q - ∫ t in (-2:ℝ)..5, firstStep e p q d t‖ ≤ responseK*e := by
  have hs := twist_slice hp hd hq
  have ho := hs.onLine r.pos 1
  rw [ofReal_one,mul_one] at ho
  have h := Estimate.mk r.toRootRegime hs sliceK_pos ho r.size
  rw [raw_twist r.pos hp hs]
  have hh := h.transfer_error
  dsimp only [transfer] at hh
  rw [show (5:ℝ)-1 = 4 by norm_num] at hh
  exact hh

theorem SmallStep.defect (r : SmallStep e) (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) (hq : ‖q‖ ≤ 2) :
    ‖raw p q - raw p 0 - q*(Real.sqrt e*N:ℝ)‖ ≤ defectK*e := by
  have hf (z) (hz : ‖z‖ ≤ 2) : IntervalIntegrable (firstStep e p z d) volume (-2) 5 :=
    ((weight_cont e).continuousOn.mul (twist_slice hp hd hz).2.1).intervalIntegrable_of_Icc (by norm_num)
  have h₀ : ‖(0:ℂ)‖ ≤ 2 := by norm_num
  have hi : (∫ t in (-2:ℝ)..5, firstStep e p q d t) -
      (∫ t in (-2:ℝ)..5, firstStep e p 0 d t) = q * ∫ t in (-2:ℝ)..5, gaussianStep p t := by
    rw [← intervalIntegral.integral_sub (hf q hq) (hf 0 h₀)]
    simp_rw [firstStep,leading_step hp,intervalIntegral.integral_const_mul]
  have h₁ := r.first hp hd hq
  have h₂ := r.first hp hd h₀
  have h₃ : ‖q*((∫ t in (-2:ℝ)..5, gaussianStep p t) - (Real.sqrt e*N:ℝ))‖ ≤ 2*(gaussianK*e) := by
    rw [norm_mul]
    exact mul_le_mul hq (gaussian_integral r.toRootRegime r.half hp hd) (norm_nonneg _) (by norm_num)
  have h₄ := norm_add_le_of_le ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃
  rw [mul_sub,← hi] at h₄
  convert h₄ using 1
  · congr 1; ring
  · unfold defectK; ring

end Oscillator.Prescribe
end ReturnLaws
