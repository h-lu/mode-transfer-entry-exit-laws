module

public import Statement
public import Proofs.ZeroJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The center found by contraction, with displacement and invertibility -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}
variable {Z : ℂ → Planes}

def step (Z : ℂ → Planes) (x : ℂ) := x - conjCLE (Z x 1)

theorem step_fixed (Z : ℂ → Planes) (x : ℂ) : step Z x = x ↔ Z x 1 = 0 := by
  simp [step]

theorem step_dist (Z : ℂ → Planes) (x : ℂ) : ‖x-step Z x‖ ≤ ‖Z x‖ := by
  rw [step,sub_sub_cancel,conjCLE_apply,norm_conj]
  exact component_le _ _

theorem step_deriv (h : DifferentiableAt ℝ Z x) :
    HasFDerivAt (step Z) (1 - conjCLE.toContinuousLinearMap.comp
      ((component 1).comp (fderiv ℝ Z x))) x :=
  (hasFDerivAt_id x).fun_sub
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      ((component 1).hasFDerivAt.comp x h.hasFDerivAt))

theorem step_eq (h : DifferentiableAt ℝ Z x) (u : ℂ) :
    fderiv ℝ (step Z) x u = u-conjCLE (fderiv ℝ Z x u 1) := by
  rw [(step_deriv h).fderiv]; rfl

structure Root (Z : ℂ → Planes) (w c : ℂ) (η : ℝ) : Prop where
  near : dist c w ≤ 2*η
  zero : Z c 1 = 0
  simple : ∀ u : ℂ, fderiv ℝ Z c u 1 = 0 → u = 0
  unique : ∀ x ∈ closedBall w (1/8), Z x 1 = 0 → x = c

namespace Jet
variable (h : Jet Z w η) (ht : η ≤ 1/32)
include h ht

theorem contract (hx : x ∈ closedBall w (1/8)) :
    DifferentiableAt ℝ (step Z) x ∧ ‖fderiv ℝ (step Z) x‖ ≤ 1/2 := by
  have hx' := closedBall_subset_closedBall (show (1:ℝ)/8 ≤ 1 by norm_num) hx
  have hd := (h.smooth x hx').differentiableAt (by simp)
  refine ⟨(step_deriv hd).differentiableAt,
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro u
  have hh := (component_le _ 1).trans (h.bound x hx' u)
  rw [PiLp.sub_apply,line,pair_snd] at hh
  rw [step_eq hd,← norm_conj, map_sub,conjCLE_apply,starRingEnd_self_apply,norm_sub_rev]
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [ht,mem_closedBall.mp hx])
    (norm_nonneg _))

theorem half : HalfMap ℝ (step Z) w (1/8) := by
  have hd := fun y hy => (h.contract ht (x := y) hy).1
  have hb := fun y hy => (h.contract ht (x := y) hy).2
  refine ⟨by norm_num,?_,hd,hb⟩
  intro x hx
  have hh := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd hb
    (mem_closedBall_self (by norm_num)) hx
  rw [mem_ball,dist_comm,dist_eq_norm]
  rw [mem_closedBall,dist_eq_norm] at hx
  rw [norm_sub_rev (step Z x)] at hh
  linarith only [norm_sub_le_norm_sub_add_norm_sub w (step Z w) (step Z x),hh,hx,
    step_dist Z w,h.init,ht]

theorem root : ∃ c, Root Z w c η := by
  obtain ⟨c,hc,he⟩ := (h.half ht).fixed
  refine ⟨c,?_,(step_fixed Z c).mp he,?_,fun x hx hz =>
    (h.half ht).unique hx hc ((step_fixed _ _).mpr hz) he⟩
  · rw [dist_comm,dist_eq_norm]
    exact ((h.half ht).error (mem_closedBall_self (by norm_num)) hc he).trans
      (mul_le_mul_of_nonneg_left ((step_dist _ _).trans h.init) (by norm_num))
  intro u hu
  have hh := (fderiv ℝ (step Z) c).le_of_opNorm_le ((h.half ht).small _ hc) u
  have hd := (h.smooth c (closedBall_subset_closedBall (by norm_num) hc)).differentiableAt
    (by simp)
  rw [step_eq hd,hu,map_zero,sub_zero] at hh
  exact norm_eq_zero.mp (by linarith only [hh,norm_nonneg u])

end Jet

def width : ℝ := 1/256

theorem width_pos : 0 < width := by norm_num [width]

theorem Root.subset (h : Root Z w c η) (ht : η ≤ 1/1024) :
    closedBall c width ⊆ closedBall w (1/8) :=
  closedBall_subset_closedBall' (by unfold width; linarith only [h.near,ht])

theorem Root.radial {R : ℂ → ℝ} (h : Root Z w c η) (hj : Jet Z w η) (ht : η ≤ 1/1024)
    (hs : ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ R x ∧ 0 < R x ∧ R x ≤ η ∧ ‖fderiv ℝ R x‖ ≤ η)
    (hc : ‖Z c‖ ≤ η*R c) : Radial Z R c width (10*η) := by
  have hp := (norm_nonneg _).trans hj.init
  have hi : closedBall c width ⊆ closedBall w 1 :=
    (h.subset ht).trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨_,hr,hr',_⟩ := hs c (hi (mem_closedBall_self width_pos.le))
  have hw : 2*R c < width := by unfold width; linarith only [hr',ht]
  refine ⟨hr,hw,by positivity,by linarith,?_,fun x hx => ⟨hj.smooth _ (hi hx),(hs _ (hi hx)).1⟩,
    fun x hx => ⟨(hs _ (hi hx)).2.1,(hs _ (hi hx)).2.2.2.trans (by linarith only [hp])⟩,?_,?_⟩
  · exact hc.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) hr.le)
  · intro x hx u hu
    apply (hj.bound x (hi hx) u).trans
    rw [hu,mul_one]
    rw [mem_closedBall,width] at hx
    linarith only [hx,ht,h.near,dist_triangle x c w]
  · intro x hx u hu
    apply (hj.bound x (hi (closedBall_subset_closedBall hw.le hx)) u).trans
    rw [hu,mul_one]
    linarith only [hp,mem_closedBall.mp hx,hr',h.near,dist_triangle x c w]

end Atlas
end Oscillator
end ReturnLaws
