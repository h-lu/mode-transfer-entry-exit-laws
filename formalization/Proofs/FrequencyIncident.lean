module

public import Statement
public import Proofs.FrequencySaddle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The column imported from the physical entrance, in both detuning ranges -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1

def incident (e ν : ℝ) := atten e (z ν (-3))

theorem atten_comp (e : ℝ) (w : ℂ) :
    atten e w * kernel e (w^2) 1 0 = 1 := by
  rw [← atten_one,kernel,kernel,← exp_add]
  convert exp_zero using 2
  ring

theorem z_entry (ν : ℝ) : I*ν+z ν (-3) = -2 := by
  unfold z; push_cast; ring

theorem Column.input_below (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (-2) = pair 0 1)
    (hs : 0 ≤ ((z ν (-3))^2).re) :
    ‖Y (I*ν) 0‖ ≤ 60*L^3*Real.sqrt e ∧
    ‖Y (I*ν) 1 - incident e ν‖ ≤ backwardK L*(e*logScale e) := by
  have hw := Ray.input hv
  have h := Backward.mk (hy.ray hj hL hw) r.toRootRegime hw.sq hs r.back
  have ht : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have hu : Y (I*ν+(1:ℝ)*z ν (-3)) 0 = 0 := by simp only [ofReal_one,one_mul,z_entry,hi,pair_fst]
  have h₁ : Y (I*ν+(1:ℝ)*z ν (-3)) 1 = 1 := by simp only [ofReal_one,one_mul,z_entry,hi,pair_snd]
  have hh := And.intro (h.initial_v hu h₁ ht) (h.second_order hu h₁ ht)
  simp only [ofReal_zero,zero_mul,add_zero,atten_one] at hh
  exact hh

theorem Column.input_above (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (-2) = pair 0 1)
    (hs : ((z ν (-3))^2).re ≤ 0) :
    ‖Y (I*ν) 0‖ ≤ 32*L^2*Real.sqrt e*‖incident e ν‖ ∧
    ‖Y (I*ν) 1 - incident e ν‖ ≤ 48*L^3*(e*logScale e)*‖incident e ν‖ := by
  have hw := Ray.input hv
  have h := Backward.mk (swap_system (hy.ray hj hL hw) 1) r.toRootRegime
    (by rw [norm_neg]; exact hw.sq) (by rw [neg_re]; linarith) r.back
  have ht : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have hu : kernel e ((z ν (-3))^2) 1 1 * Y (I*ν+(1:ℝ)*z ν (-3)) 1 = 1 := by
    simp only [kernel_self,ofReal_one,one_mul,z_entry,hi,pair_snd]
  have h₁ : kernel e ((z ν (-3))^2) 1 1 * Y (I*ν+(1:ℝ)*z ν (-3)) 0 = 0 := by
    simp only [kernel_self,ofReal_one,one_mul,z_entry,hi,pair_fst]
  have hh := h.initial_u hu h₁ ht
  simp only [ofReal_zero,zero_mul,add_zero] at hh
  have hb {c : ℝ} {a b : ℂ} (hi' : ‖kernel e (z ν (-3)^2) 1 0 * a - b‖ ≤ c) :
      ‖a - incident e ν * b‖ ≤ c * ‖incident e ν‖ := by
    have hm := mul_le_mul_of_nonneg_left hi' (norm_nonneg (incident e ν))
    rw [← norm_mul,mul_sub,← mul_assoc,incident,atten_comp,one_mul,mul_comm _ c] at hm
    exact hm
  refine ⟨?_,by simpa using hb hh.1⟩
  simpa only [mul_zero,sub_zero] using hb (a := Y (I*ν) 0) (b := 0)
    (c := 32*L^2*Real.sqrt e) (by rw [sub_zero]; exact hh.2)

def amp (e ν : ℝ) := 1 + ‖incident e ν‖

theorem amp_ge (e ν : ℝ) : 1 ≤ amp e ν := le_add_of_nonneg_right (norm_nonneg _)

theorem amp_pos (e ν : ℝ) : 0 < amp e ν := one_pos.trans_le (amp_ge _ _)

theorem incident_le (e ν : ℝ) : ‖incident e ν‖ ≤ amp e ν := le_add_of_nonneg_left one_pos.le

def inputU (L : ℝ) := 60*L^3+32*L^2
def inputV (L : ℝ) := backwardK L+48*L^3

theorem Column.from_input (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (-2) = pair 0 1) :
    ‖Y (I*ν) 0‖ ≤ inputU L*Real.sqrt e*amp e ν ∧
    ‖Y (I*ν) 1 - incident e ν‖ ≤ inputV L*(e*logScale e)*amp e ν := by
  have hl := r.Lpos
  have he := r.pos
  have hm := r.log_pos
  have hk := backwardK_pos hl
  unfold inputU inputV
  rcases le_total 0 ((z ν (-3))^2).re with h|h
  · obtain ⟨hu,hv'⟩ := hy.input_below hj hL r hv hi h
    refine ⟨hu.trans ?_,hv'.trans ?_⟩
    · apply le_trans _ (le_mul_of_one_le_right (by positivity) (amp_ge _ _))
      gcongr; exact le_add_of_nonneg_right (by positivity)
    · apply le_trans _ (le_mul_of_one_le_right (by positivity) (amp_ge _ _))
      gcongr; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨hu,hv'⟩ := hy.input_above hj hL r hv hi h
    refine ⟨hu.trans ?_,hv'.trans ?_⟩
    · gcongr
      · exact le_add_of_nonneg_left (by positivity)
      · exact incident_le _ _
    · gcongr
      · exact le_add_of_nonneg_left hk.le
      · exact incident_le _ _

def incidentLoad (L : ℝ) := inputV L + 1 + 12*L*inputU L
def sideU (L : ℝ) := (8*L+1)*incidentLoad L
def sideV (L : ℝ) := 16*L^2*incidentLoad L + inputV L + 12*L*inputU L

theorem Column.side_bounds (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (-2) = pair 0 1)
    (hx : x ∈ Icc (2:ℝ) 4) :
    ‖readout Y e ν x 0‖ ≤ sideU L*e*amp e ν ∧
    ‖readout Y e ν x 1 - incident e ν‖ ≤ sideV L*(e*logScale e)*amp e ν := by
  obtain ⟨hu,hv'⟩ := hy.from_input hj hL r hv hi
  obtain ⟨hw,ha,hb⟩ := hy.estimate hj hL r hv hx
  have hl := r.Lpos
  have he := r.pos
  have hr := r.root
  have hm := r.log_pos
  have hA := amp_pos e ν
  have hU : 0 < inputU L := by unfold inputU; positivity
  have hV : 0 < inputV L := add_pos (backwardK_pos hl) (by positivity)
  have hload : load Y e ν L ≤ incidentLoad L*amp e ν := by
    have h₀ : ‖Y (I*ν) 0‖ ≤ inputU L*amp e ν := hu.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU.le r.small) hA.le)
    have h₁ := hv'.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hV.le (r.log_root.trans r.small)) hA.le)
    have h₂ := mul_le_of_le_one_right (show 0 ≤ 12*L by positivity) r.small
    unfold load incidentLoad
    linarith only [norm_le_norm_sub_add (Y (I*ν) 1) (incident e ν),h₁,incident_le e ν,
      mul_le_mul h₂ h₀ (norm_nonneg _) (by positivity)]
  refine ⟨ha.trans ?_,?_⟩
  · unfold sideU
    apply (mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ (8*L+1)*e)).trans
    exact le_of_eq (by ring)
  have h₂ : ‖D.single e ν (z ν x)*Y (I*ν) 0‖ ≤ 12*L*inputU L*(e*logScale e)*amp e ν := by
    rw [norm_mul]
    apply (mul_le_mul hw hu (norm_nonneg _) (by positivity)).trans
    calc
      _ = 12*L*inputU L*e*amp e ν := by
        linear_combination 12*L*inputU L*amp e ν * Real.sq_sqrt he.le
      _ ≤ _ := by gcongr; exact r.le_log
  have h₃ := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ 16*L^2)) (by positivity))
  convert norm_add_le_of_le (norm_add_le_of_le h₃ hv') h₂ using 1
  · congr 1; ring
  · unfold sideV; ring

end Oscillator
end ReturnLaws
