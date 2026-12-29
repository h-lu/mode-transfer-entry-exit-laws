module

public import Statement
public import Proofs.AiryDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The weighted mean identity for a regular turning coordinate -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def kernel (t : ℝ) := 3/2 * t^(1/2:ℝ)
theorem kernel_cont : Continuous kernel := by
  exact continuous_const.mul (continuous_id'.rpow_const fun _ => Or.inr (by norm_num))

theorem kernel_dx (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^(3/2:ℝ)) (kernel t) t := by
  have hh := (hasDerivAt_id' t).rpow_const (p := 3/2) (Or.inr (by norm_num))
  rwa [one_mul,show (3:ℝ)/2-1 = 1/2 by norm_num] at hh

theorem kernel_id (ht : 0 ≤ t) : t^(3/2:ℝ) = 2/3 * (t*kernel t) := by
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add' ht (by norm_num),Real.rpow_one,kernel]
  ring

variable {f g : (Member a b 𝒦) → ℝ → ℝ} {w : ℝ → ℝ}

theorem Joint.segment_cts (hf : S.Joint f) (hw : Continuous w) (hx : x ∈ S.span i) :
    ContinuousOn (fun t => f i (S.segment i x t)*w t) (Icc (0:ℝ) 1) := by
  have hs : Continuous (S.segment i x) := by unfold segment; fun_prop
  exact ((hf.slice _).comp hs.continuousOn (fun _ ht => segment_mem hx ht)).mul hw.continuousOn

theorem Diff.mean_identity (hf : S.Diff f g) (hx : x ∈ S.span i) :
    S.avg kernel f i x + (x-S.turn i)*(2/3) * S.avg (fun t => t*kernel t) g i x = f i x := by
  let T := S.segment i x
  let F := fun t => f i (T t) * kernel t
  let G := fun t => g i (T t) * (t * kernel t)
  let C := (x-S.turn i)*(2/3)
  let W := fun t => f i (T t)*t^(3/2:ℝ)
  have hF : ContinuousOn F (Icc (0:ℝ) 1) := hf.self.segment_cts kernel_cont hx
  have hG : ContinuousOn G (Icc (0:ℝ) 1) :=
    hf.slope.segment_cts (continuous_id'.mul kernel_cont) hx
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt W (F t + C*G t) (Icc (0:ℝ) 1) t := by
    have hd := (hf.dx i _ (segment_mem hx ht)).comp t
      (S.segment_dt i x t).hasDerivWithinAt (fun _ hu => segment_mem hx hu)
    apply (hd.mul (kernel_dx t).hasDerivWithinAt).congr_deriv
    rw [kernel_id ht.1]
    simp only [F,G,T,C,Function.comp_apply]
    ring
  have hi := interval_delta (g := fun t => F t+C*G t)
    (hF.add (continuousOn_const.mul hG)) hv
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable_of_Icc zero_le_one)
    ((hG.intervalIntegrable_of_Icc zero_le_one).const_mul C),intervalIntegral.integral_const_mul] at hi
  apply hi.trans
  simp [W,T,segment,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]

def rootSlope (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) := S.quotient i x ^ (1/2:ℝ)
def rootData (S : Side a b 𝒦) : S.Twice S.rootSlope :=
  S.quotientData.power S.quotient_pos (1/2)
def mean (S : Side a b 𝒦) := S.avg kernel S.rootSlope
def meanData (S : Side a b 𝒦) : S.Twice S.mean := S.rootData.avg kernel_cont

theorem root_pos (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) (hx : x ∈ S.span i) :
    0 < S.rootSlope i x := Real.rpow_pos_of_pos (S.quotient_pos i x hx) _

theorem mean_pos (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) (hx : x ∈ S.span i) :
    0 < S.mean i x := by
  apply intervalIntegral.integral_pos zero_lt_one (S.rootData.first.self.segment_cts kernel_cont hx)
  · exact fun t ht => (mul_pos (S.root_pos i _ (segment_mem hx (Ioc_subset_Icc_self ht)))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _))).le
  refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
  simpa [segment,kernel] using
    mul_pos (S.root_pos i x hx) (by norm_num : (0:ℝ) < 3/2)

end Side

end Airy
end ReturnLaws
