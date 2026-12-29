module

public import Statement
public import Proofs.AiryDominated

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Deforming the endpoint and direction of a ray -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
variable {P : ℂ → ℂ}

theorem ray_primitive (hp : ∀ z, HasDerivAt P (atom n x z) z) (hd : Sector d) (z : ℂ) :
    Tendsto (fun t => P (line z d t)) atTop (𝓝 (ray n x z d + P z)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (ray_int hd n x z) tendsto_id).add_const (P z)
  have hc : Continuous (fun t => d * atom n x (line z d t)) := by
    unfold atom cubic line; fun_prop
  refine h.congr ?_
  exact fun t => by
    change (∫ r in (0:ℝ)..t, d * atom n x (line z d r)) + P z = P (line z d t)
    have hv (r : ℝ) (_ : r ∈ uIcc 0 t) :
        HasDerivAt (P ∘ line z d) (d * atom n x (line z d r)) r := by
      rw [mul_comm]
      exact (hp _).comp r (line_deriv _ _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hc.intervalIntegrable _ _)]
    simp [line]

def path (a b : ℂ) := line a (b-a)

@[simp] theorem path_start (a b : ℂ) : path a b 0 = a := by simp [path,line]
@[simp] theorem path_end (a b : ℂ) : path a b 1 = b := by simp [path,line]
theorem path_cts (a b : ℂ) : Continuous (path a b) := line_cts ..

/-- The small segment closing two truncated rays at infinity contributes
nothing in the limit. Both basepoints and directions may change. -/
theorem close_segment (hp : ∀ z, HasDerivAt P (atom n x z) z)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, Sector (path d f s)) (z c : ℂ) :
    Tendsto (fun t => P (line c f t) - P (line z d t)) atTop (𝓝 0) := by
  have hh := atom_tail (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (continuous_const (y := x)) (path_cts z c) (path_cts d f) hs n
  have ht : Tendsto (fun t => ‖c-z‖ * Real.exp (-t) +
      ‖f-d‖ * (t*Real.exp (-t))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ‖c-z‖).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ‖f-d‖))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with t hu ht'
  let F := fun s => line (path z c s) (path d f s) t
  let E := c-z+(f-d)*t
  have hv (s : ℝ) : HasDerivAt F E s :=
    (line_deriv z (c-z) s).add ((line_deriv d (f-d) s).mul_const (t:ℂ))
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖atom n x (F s) * E‖ ≤ Real.exp (-t) * ‖E‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu s hs) (norm_nonneg _)
  have hv' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => ((hp _).comp s (hv s)).hasDerivWithinAt) hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply,F,path_end,path_start,sub_zero,norm_one,mul_one] at hv'
  apply hv'.trans
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans_eq
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht']
  ring

theorem deform (hs : ∀ s ∈ Icc (0:ℝ) 1, Sector (path d f s)) (n : ℕ) (x : ℝ) (z c : ℂ)
    (hp : ∀ z, HasDerivAt P (atom n x z) z) :
    ray n x z d + P z = ray n x c f + P c := by
  have hd := hs 0 (left_mem_Icc.mpr zero_le_one)
  have hf := hs 1 (right_mem_Icc.mpr zero_le_one)
  rw [path_start] at hd
  rw [path_end] at hf
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    ((ray_primitive hp hf c).sub (ray_primitive hp hd z)) (close_segment hp hs z c))).symm

end Airy
end ReturnLaws
