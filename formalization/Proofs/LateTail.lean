module

public import Statement
public import Proofs.LateKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Tail mass and a lower bound on short increments -/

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

theorem exp_tail_width (hk : 0 < κ) (hl : 0 < l) (ht : t ≤ T) :
    (∫ u in t..T, Real.exp (-κ*((u-t)/l))) ≤ max 1 κ⁻¹ * min l (T-t) := by
  rcases le_total l (T-t) with hh|hh
  · rw [min_eq_left hh]
    set g := fun z => Real.exp ((-κ/l)*z)
    have he : (fun u => Real.exp (-κ*((u-t)/l))) = fun u => g (u-t) := by
      funext u; unfold g; congr 1; ring
    have hn : -κ/l ≠ 0 := div_ne_zero (neg_ne_zero.mpr hk.ne') hl.ne'
    rw [he,intervalIntegral.integral_comp_sub_right g,sub_self]
    unfold g
    rw [intervalIntegral.integral_comp_mul_left Real.exp hn,integral_exp,
      mul_zero,Real.exp_zero,smul_eq_mul,inv_div,div_neg,neg_mul,← mul_neg,neg_sub]
    calc
      _ ≤ l/κ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
      _ ≤ _ := by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le
  rw [min_eq_right hh]
  have hc : Continuous (fun u => Real.exp (-κ*((u-t)/l))) := by fun_prop
  refine (intervalIntegral.integral_mono_on ht (hc.intervalIntegrable t T)
    (intervalIntegrable_const (c := 1)) ?_).trans ?_
  · intro u hu
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
      (div_nonneg (sub_nonneg.mpr hu.1) hl.le))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  exact le_mul_of_one_le_left (sub_nonneg.mpr ht) (le_max_left _ _)

def tailWeight (S : Shot s) (c₂ : ℝ) :=
  upperWeight S c₂ * max 1 (Action.decay S)⁻¹

def massUnit (G : Graph s) (S : Shot s) (T e t : ℝ) :=
  G.peak S e t * S.width T e t

namespace Weights
variable (h : G.Weights S T C c₁ c₂)
include h

theorem tail_pos : 0 < tailWeight S c₂ :=
  mul_pos h.upper_pos (lt_max_of_lt_left zero_lt_one)

theorem gap_lower (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (ha : a ∈ Icc (0:ℝ) T)
    (hb : b ∈ Icc (0:ℝ) T) (hab : a ≤ b) (hb' : b ≤ t+S.naturalWidth e t) :
    lowerWeight S c₁ * G.peak S e t * (b-a) ≤ G.A S T e a - G.A S T e b := by
  rw [h.A_diff he ha hb]
  have hh := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := lowerWeight S c₁ * G.peak S e t))
    (h.kernel_int he ha hb) (fun u hu => h.kernel_lower he ht
      (Icc_subset_Icc ha.1 hb.2 hu) (hu.2.trans hb'))
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] at hh

theorem tail_lower (he : 0 < e) (ht : t ∈ Ico (0:ℝ) T) :
    lowerWeight S c₁ * G.massUnit S T e t ≤ G.A S T e t := by
  have hi := Ico_subset_Icc_self ht
  have hw : t ≤ t + S.width T e t := le_add_of_nonneg_right (Shot.width_pos he ht).le
  have hb : t + S.width T e t ∈ Icc 0 T := ⟨ht.1.trans hw,S.width_end _ _ _⟩
  have hh := h.gap_lower he hi hi hb hw (add_le_add le_rfl (S.width_le _ _ _))
  have hn := h.A_anti he |>.antitoneOn hb (right_mem_Icc.mpr h.length.le) hb.2
  rw [A_end] at hn
  rw [add_sub_cancel_left,mul_assoc] at hh
  exact hh.trans (sub_le_self _ hn)

theorem tail_upper (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) :
    G.A S T e t ≤ tailWeight S c₂ * G.massUnit S T e t := by
  have hT := right_mem_Icc.mpr h.length.le
  have hn := naturalWidth_pos (S := S) he ht.1
  have hc : Continuous (fun u => upperWeight S c₂ * G.peak S e t *
      Real.exp (-Action.decay S * ((u-t)/S.naturalWidth e t))) := by fun_prop
  have hh := intervalIntegral.integral_mono_on ht.2
    (h.kernel_int he ht hT) (hc.intervalIntegrable t T)
    (fun u hu => h.kernel_upper he ht (Icc_subset_Icc_left ht.1 hu) hu.1)
  rw [intervalIntegral.integral_const_mul] at hh
  apply hh.trans
  have hp := mul_pos h.upper_pos (peak_pos G S he t)
  refine (mul_le_mul_of_nonneg_left (exp_tail_width h.action.decay_pos hn ht.2) hp.le).trans_eq ?_
  rw [tailWeight,massUnit,Shot.width_eq]
  ring

theorem peak_bound (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) :
    G.peak S e t * S.w e ≤ 1 := by
  rw [peak,div_mul_cancel₀ _ (S.w_pos he).ne',Real.exp_le_one_iff]
  have hh := h.action.mono.monotoneOn (left_mem_Icc.mpr h.length.le) ht ht.1
  rw [h.action.zero] at hh
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) he.le

theorem A_bound (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) :
    G.A S T e t ≤ tailWeight S c₂ := by
  apply (h.tail_upper he ht).trans
  exact mul_le_of_le_one_right h.tail_pos.le ((mul_le_mul_of_nonneg_left
    ((S.width_le T e t).trans (naturalWidth_le he ht.1))
    (peak_pos G S he t).le).trans (h.peak_bound he ht))

end Weights
end Graph
end ReturnLaws
