module

public import Statement
public import Proofs.SmoothBase
public import Proofs.HalfMap
public import Proofs.FlatExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact inversion for a prescribed flat output -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
open Metric
variable {T : ℂ → ℂ}

def iterate (T : ℂ → ℂ) (e : ℝ) (p q : ℂ) :=
  q - (raw p q - T p) / (Real.sqrt e*N:ℝ)

def chooseInput (T : ℂ → ℂ) (p : ℂ) :=
  Classical.epsilon (fun q => q ∈ closedBall (0:ℂ) 1 ∧ raw p q = T p)

theorem iterate_smooth (hT : ContDiffAt ℂ ∞ T p) (e : ℝ) (q : ℂ) :
    ContDiffAt ℂ ∞ (Function.uncurry (iterate T e)) (p,q) :=
  contDiffAt_snd.sub (((raw_smooth contDiffAt_fst contDiffAt_snd).sub
    (hT.comp _ contDiffAt_fst)).div_const _)

theorem fixed_iff (T : ℂ → ℂ) (he : 0 < e) (p q : ℂ) :
    iterate T e p q = q ↔ raw p q = T p := by
  have hn := N_pos
  have hne : ((Real.sqrt e*N:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [iterate,sub_eq_self,div_eq_zero_iff,or_iff_left hne,sub_eq_zero]

theorem iterate_zero (he : 0 < e) (T : ℂ → ℂ) (p : ℂ) :
    ‖iterate T e p 0‖ ≤ (‖raw p 0‖+‖T p‖) / (Real.sqrt e*N) := by
  have hn := N_pos
  rw [iterate,zero_sub,norm_neg,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem small_step_scale : Small fun e => (defectK+2)*e ≤ 1/2*(Real.sqrt e*N) := by
  have ht := ((length_small 1).const_mul (defectK+2)).eventually_lt_const
    (show (defectK+2)*0 < N/2 by linarith [N_pos])
  filter_upwards [ht,ScaleLimit.pos] with e h he
  rw [root_scale] at h
  have hi := mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg e)
  rw [mul_assoc,Real.mul_self_sqrt he.le] at hi
  linarith only [hi]

theorem FlatTarget.iterate_bound (h : FlatTarget T) :
    Small fun e => ∀ p ∈ disk e, ∀ q : ℂ, ‖q‖ ≤ 2 → ‖iterate T e p q‖ ≤ 1/2 := by
  filter_upwards [small_step,small_step_scale,h 1,base_flat 1] with e r hs ht hb
  intro p hp q hq
  obtain ⟨d,hd,hp'⟩ := disk_shift hp
  have hn := N_pos
  have he := r.pos
  have hne : ((Real.sqrt e*N:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hi := r.defect hp' hd hq
  have hu := (ht p hp).2
  have hv := (hb p hp).2
  rw [pow_one] at hu hv
  have heq : iterate T e p q =
      -((raw p q - raw p 0 - q*(Real.sqrt e*N:ℝ)) + (raw p 0 - T p)) / (Real.sqrt e*N:ℝ) := by
    unfold iterate
    field_simp; ring
  rw [heq,norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀
    (by positivity)]
  exact (norm_add_le_of_le hi ((norm_sub_le _ _).trans (add_le_add hv hu))).trans
    (by linarith only [hs])

theorem FlatTarget.maps (h : FlatTarget T) :
    Small fun e => ∀ p ∈ disk e, HalfMap ℂ (iterate T e p) 0 1 := by
  filter_upwards [h.iterate_bound] with e hh
  intro p hp
  have hd (q : ℂ) : DifferentiableAt ℂ (iterate T e p) q := by
    have hr : ContDiffAt ℂ ∞ (raw p) q :=
      raw_smooth (P := fun _ => p) (Q := fun t => t) contDiffAt_const (by fun_prop)
    exact differentiableAt_id.sub (((hr.differentiableAt (by simp)).sub_const _).div_const _)
  refine ⟨one_pos,?_,fun q _ => hd q,?_⟩
  · intro q hq
    rw [mem_closedBall,dist_zero_right] at hq
    rw [mem_ball,dist_zero_right]
    exact (hh p hp q (by linarith)).trans_lt (by norm_num)
  · intro q hq
    have hl := Extension.derivative_le (g := iterate T e p) (y := q)
      (M := 1/2) one_pos (fun z hz =>
        ⟨hd z,hh p hp z (by
          rw [mem_closedBall,dist_zero_right] at hq
          rw [mem_closedBall_iff_norm] at hz
          linarith only [hq,hz,norm_le_norm_sub_add z q])⟩)
    rwa [div_one] at hl

theorem half_solution (hm : HalfMap ℂ (iterate T e p) 0 1) (he : 0 < e) :
    chooseInput T p ∈ closedBall (0:ℂ) 1 ∧ raw p (chooseInput T p) = T p := by
  obtain ⟨z,hz,hf⟩ := hm.fixed
  exact Classical.epsilon_spec (p := fun q => q ∈ closedBall (0:ℂ) 1 ∧ raw p q = T p)
    ⟨z,hz,(fixed_iff T he _ _).mp hf⟩

theorem FlatTarget.exact (h : FlatTarget T) :
    Small fun e => ∀ p ∈ disk e, ‖chooseInput T p‖ ≤ 1 ∧ raw p (chooseInput T p) = T p := by
  filter_upwards [h.maps,ScaleLimit.pos] with e hm he
  intro p hp
  simpa only [mem_closedBall,dist_zero_right] using half_solution (hm _ hp) he

theorem FlatTarget.input_smooth (h : FlatTarget T) :
    Small fun e => ∀ p ∈ ball (1/(e:ℂ)) 1, ContDiffAt ℂ ∞ (chooseInput T) p := by
  filter_upwards [h.maps,h 0,ScaleLimit.pos] with e hm ht he
  intro p hp
  have h₀ := ball_subset_closedBall hp
  have hs := half_solution (hm p h₀) he
  refine (hm p h₀).smooth (u := chooseInput T) (iterate_smooth (ht p h₀).1 _ _) hs.1
    ((fixed_iff T he _ _).mpr hs.2) ?_
  filter_upwards [isOpen_ball.mem_nhds hp] with y hy
  intro z hz hf
  have hh := hm y (ball_subset_closedBall hy)
  have h₁ := half_solution hh he
  exact hh.unique h₁.1 hz ((fixed_iff T he _ _).mpr h₁.2) hf

theorem FlatTarget.input_flat (h : FlatTarget T) (n : ℕ) :
    Small fun e => ∀ p ∈ disk e, ‖chooseInput T p‖ ≤ e^n := by
  have hl := ((length_small 1).const_mul 4).eventually_lt_const
    (show (4:ℝ)*0 < N by simp [N_pos])
  filter_upwards [h.maps,h (n+1),base_flat (n+1),ScaleLimit.pos,hl] with e hm ht hb he hs
  intro p hp
  have hh := hm _ hp
  have hu := half_solution hh he
  have hi := hh.error (mem_closedBall_self zero_le_one) hu.1 ((fixed_iff T he _ _).mpr hu.2)
  rw [zero_sub,norm_neg,zero_sub,norm_neg] at hi
  have ht' := (ht p hp).2
  have hb' := (hb p hp).2
  have hr := Real.sqrt_pos.mpr he
  have hn := N_pos
  rw [root_scale] at hs
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (iterate_zero he T p) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_left hs.le (mul_pos (pow_pos he n) hr).le
  rw [mul_mul_mul_comm (e^n),Real.mul_self_sqrt he.le] at ha
  rw [pow_succ] at ht' hb'
  linarith only [ha,ht',hb']

end Oscillator.Prescribe
end ReturnLaws
