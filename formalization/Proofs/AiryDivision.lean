module

public import Statement
public import Proofs.AirySegment

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A strictly positive smooth quotient on both sides of the simple zero -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def quotient (S : Side a b 𝒦) :=
  S.avg (fun _ => 1) (fun i x => i.jetAt 1 x * S.σ)

def quotientData (S : Side a b 𝒦) : S.Twice S.quotient :=
  S.slopeData.avg continuous_const

theorem qformula (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) :
    S.quotient i x = (∫ t in (0:ℝ)..1, i.jetAt 1 (S.segment i x t)) * S.σ := by
  simp only [quotient,avg,mul_one,intervalIntegral.integral_mul_const]

theorem first_deriv (hx : x ∈ S.span i) :
    HasDerivWithinAt i.Q (i.jetAt 1 x) (S.span i) x := by
  have hv := (S.potential_diff (by decide : 0 ≤ 2)).dx i x hx
  rwa [i.zero_jet] at hv

theorem factor (hx : x ∈ S.span i) :
    S.σ * (x-S.turn i) * S.quotient i x = i.Q x := by
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (i.Q ∘ S.segment i x) (i.jetAt 1 (S.segment i x t) * (x-S.turn i))
        (Icc (0:ℝ) 1) t :=
    (first_deriv (segment_mem hx ht)).comp t (S.segment_dt i x t).hasDerivWithinAt
      (fun _ hu => segment_mem hx hu)
  have ht : Continuous (S.segment i x) := by unfold segment; fun_prop
  have hp := ((S.potential (by decide : 1 ≤ 3)).slice i).comp ht.continuousOn
    (show MapsTo (S.segment i x) (Icc (0:ℝ) 1) (S.span i) from fun _ hu => segment_mem hx hu)
  have hh := interval_delta (g := fun t => i.jetAt 1 (S.segment i x t)*(x-S.turn i))
    (hp.mul continuousOn_const) hc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [intervalIntegral.integral_mul_const,Function.comp_apply,Function.comp_apply,
    show S.segment i x 1 = x by simp [segment],
    show S.segment i x 0 = S.turn i by simp [segment],S.root,sub_zero] at hh
  rw [qformula,← hh]
  linear_combination (x - S.turn i) * (∫ t in (0:ℝ)..1, i.jetAt 1 (S.segment i x t)) * S.square

theorem quotient_off (hx : x ∈ S.span i) (he : x ≠ S.turn i) : 0 < S.quotient i x := by
  have hh := S.oriented i x hx he
  rw [← factor hx,← mul_assoc,← sq] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem at_turn (S : Side a b 𝒦) (i : (Member a b 𝒦)) : S.quotient i (S.turn i) = deriv i.Q (S.turn i)*S.σ := by
  have ht := i.next (by decide : 0 ≤ 2) (S.sub i (S.center i))
  rw [i.zero_jet] at ht
  have hv := (ht.hasDerivAt (Icc_mem_nhds (S.inner i).1 (S.inner i).2)).deriv
  rw [qformula,hv]
  simp [segment]

theorem quotient_pos (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) (hx : x ∈ S.span i) :
    0 < S.quotient i x := by
  by_cases he : x = S.turn i
  · subst x
    have hc := S.quotientData.first.self.slice i
    have hm : S.span i ∈ 𝓝 (S.turn i) := Icc_mem_nhds (S.left i) (S.right i)
    have ht := (hc.continuousAt hm).continuousWithinAt (s := Ioi (S.turn i))
    have h₀ : 0 ≤ S.quotient i (S.turn i) := by
      apply ge_of_tendsto ht
      filter_upwards [mem_nhdsWithin_of_mem_nhds hm,self_mem_nhdsWithin] with t hh hy
      exact (quotient_off hh (ne_of_gt hy)).le
    refine lt_of_le_of_ne h₀ ?_
    rw [S.at_turn]
    exact (mul_ne_zero (S.simple i) (by rcases S.sign with h|h <;> rw [h] <;> norm_num)).symm
  exact quotient_off hx he

end Side

end Airy
end ReturnLaws
