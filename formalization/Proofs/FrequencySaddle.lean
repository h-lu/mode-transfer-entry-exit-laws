module

public import Statement
public import Proofs.FrequencyRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform estimates for the column from the left end of the saddle contour -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1

def readout (Y : ℂ → Planes) (e ν x : ℝ) (i : Fin 2) :=
  atten e (z ν x) * Y (x+1) i

def load (Y : ℂ → Planes) (e ν L : ℝ) :=
  ‖Y (I*ν) 1‖ + 12*L*Real.sqrt e * ‖Y (I*ν) 0‖

theorem Column.estimate (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) :
    ‖D.single e ν (z ν x)‖ ≤ 12*L*Real.sqrt e ∧
    ‖readout Y e ν x 0‖ ≤ (8*L+1)*e*load Y e ν L ∧
    ‖readout Y e ν x 1 - Y (I*ν) 1 - D.single e ν (z ν x)*Y (I*ν) 0‖ ≤
      16*L^2*load Y e ν L * (e*logScale e) := by
  have h := hy.front hj hL r hv hx
  have ht : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have hh := And.intro (h.homogeneous ht) (And.intro h.end_small (h.error ht))
  have hs : I*ν+z ν x = x+1 := by unfold z; abel
  simp only [← kernel_swap (κ := z ν x ^ 2),Forward.data,kernel_self,atten_one,
    ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,hs] at hh
  exact hh

theorem Column.to_saddle (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (I*ν+-4) = pair 1 0) :
    ‖Y (I*ν) 0 - 1‖ ≤ 48*L^3*(e*logScale e) ∧
    ‖Y (I*ν) 1‖ ≤ 32*L^2*Real.sqrt e ∧
    ‖Y (I*ν) 1 + D.single e ν (-4)‖ ≤ backwardK L * Real.sqrt e * (e*logScale e) := by
  have hw := Ray.negFour hv
  have hs := hy.ray hj hL hw
  have hb := Backward.mk hs r.toRootRegime hw.sq (by norm_num [pow_two]) r.back
  have ht : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have hu : Y (I*ν+(1:ℝ)*-4) 0 = 1 := by simp [hi]
  have h₁ : Y (I*ν+(1:ℝ)*-4) 1 = 0 := by simp [hi]
  have hh := And.intro (hb.initial_u hu h₁ ht) (hb.first_order hu h₁ ht)
  simp only [ofReal_zero,zero_mul,add_zero] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

def saddleLoad (L : ℝ) := 32*L^2 + 24*L

def mainU (L : ℝ) := (8*L+1)*saddleLoad L

def mainV (M L : ℝ) := 16*L^2*saddleLoad L + backwardK L + 12*L*(48*L^3) + saddleK M

theorem Column.main_bounds (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (I*ν+-4) = pair 1 0)
    (hx : x ∈ Icc (2:ℝ) 4) :
    ‖readout Y e ν x 0‖ ≤ mainU L * Real.sqrt e * e ∧
    ‖readout Y e ν x 1 - D.P₁ e ν‖ ≤ mainV M L * Real.sqrt e * (e*logScale e) := by
  obtain ⟨hu,hv',herr⟩ := hy.to_saddle hj hL r hv hi
  obtain ⟨hw,ha,hb⟩ := hy.estimate hj hL r hv hx
  have hl := r.Lpos
  have he := r.pos
  have hr := r.root
  have hm := r.log_pos
  have hu' : ‖Y (I*ν) 0‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (Y (I*ν) 0) 1
    rw [norm_one] at h
    nlinarith only [h,hu,r.back,mul_le_mul_of_nonneg_left r.log_root (by positivity : 0 ≤ L^3),
      (by positivity : 0 ≤ L^3*Real.sqrt e)]
  have hload : load Y e ν L ≤ saddleLoad L * Real.sqrt e := by
    unfold load saddleLoad
    linarith only [hv',mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 12*L*Real.sqrt e)]
  refine ⟨ha.trans ?_,?_⟩
  · unfold mainU
    apply (mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ (8*L+1)*e)).trans
    exact le_of_eq (by ring)
  have hK : 0 ≤ saddleK M := by
    have := one_pos.trans_le hj.2.1
    have := ReturnLaws.Oscillation.mass_nonneg 1 2
    unfold saddleK; positivity
  have h₁ := hj.single he hv hx r.decay
  have h₂ : ‖D.single e ν (z ν x)*(Y (I*ν) 0 - 1)‖ ≤
      12*L*Real.sqrt e*(48*L^3*(e*logScale e)) := by
    rw [norm_mul]
    exact mul_le_mul hw hu (norm_nonneg _) (by positivity)
  have h₃ := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ 16*L^2)) (by positivity))
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    r.le_log hr.le) hK)
  have h₅ := norm_add_le_of_le (norm_add_le_of_le h₃ herr) (norm_add_le_of_le h₂ h₄)
  convert h₅ using 1
  · congr 1
    ring
  · unfold mainV
    ring

end Oscillator
end ReturnLaws
