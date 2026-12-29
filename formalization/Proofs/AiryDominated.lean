module

public import Statement
public import Proofs.AiryRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An integrable majorant on compact families of rays -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
variable {J : Set ℝ} {X : ℝ → ℝ} {Z D : ℝ → ℂ}

/-- Decay is uniform in the basepoint, parameter and direction. -/
theorem atom_tail (hJ : IsCompact J) (hx : Continuous X) (hz : Continuous Z)
    (hd : Continuous D) (hs : ∀ i ∈ J, Sector (D i)) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ i ∈ J, ‖atom n (X i) (line (Z i) (D i) t)‖ ≤ Real.exp (-t) := by
  obtain ⟨L,hl⟩ := hJ.exists_bound_of_continuousOn (hz.norm.add hd.norm).continuousOn
  have hv := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (|L|^n)
  rw [mul_zero] at hv
  filter_upwards [scaled_decay hJ hx hz hd hs,eventually_ge_atTop (1:ℝ),
    hv.eventually (gt_mem_nhds zero_lt_one)] with t hc ht ht' i hi
  have hw := hl i hi
  have h₀ : 0 ≤ t := zero_le_one.trans ht
  have hm : ‖line (Z i) (D i) t‖ ≤ |L| * t := by
    have hb : ‖Z i‖ + ‖D i‖ ≤ |L| := (le_abs_self _).trans (hw.trans (le_abs_self _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    linarith only [mul_le_mul_of_nonneg_right hb h₀,le_mul_of_one_le_right (norm_nonneg (Z i)) ht]
  rw [atom,norm_mul,norm_pow,norm_exp]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm n) (Real.exp_le_exp.mpr (hc i hi))
    (Real.exp_pos _).le (by positivity)).trans
  rw [mul_pow,show -2*t = -t + -t by ring,Real.exp_add,← mul_assoc, mul_assoc (|L|^n) (t^n)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (le_of_lt ht')

theorem atom_bound (hJ : IsCompact J) (hx : Continuous X) (hz : Continuous Z)
    (hd : Continuous D) (hs : ∀ i ∈ J, Sector (D i)) (n : ℕ) :
    ∃ B : ℝ, ∀ i ∈ J, ∀ t ≥ 0,
      ‖atom n (X i) (line (Z i) (D i) t)‖ ≤ B * Real.exp (-t) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (atom_tail hJ hx hz hd hs n)
  let f := fun p : ℝ × ℝ => Real.exp p.2 * ‖atom n (X p.1) (line (Z p.1) (D p.1) p.2)‖
  have hf : Continuous f := by unfold f line atom cubic; fun_prop
  obtain ⟨B,hB⟩ := (hJ.prod (isCompact_Icc (a := 0) (b := b))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max B 1,fun i hi t ht => ?_⟩
  rcases le_total b t with hu|hu
  · exact (hb t hu i hi).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right ..))
  have hv := (le_abs_self (f (i,t))).trans ((hB (i,t) ⟨hi,ht,hu⟩).trans (le_max_left B 1))
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hv

theorem ray_int (hd : Sector d) (n : ℕ) (x : ℝ) (z : ℂ) :
    IntegrableOn (fun t => d * atom n x (line z d t)) (Ioi (0:ℝ)) := by
  obtain ⟨B,hB⟩ := atom_bound (isCompact_singleton (x := (0:ℝ)))
    (continuous_const (y := x)) (continuous_const (y := z)) (continuous_const (y := d))
    (fun _ _ => hd) n
  have hc : Continuous (fun t => d * atom n x (line z d t)) := by
    unfold atom cubic line; fun_prop
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (‖d‖*B)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB 0 rfl _ (le_of_lt ht)) (norm_nonneg _)

end Airy
end ReturnLaws
