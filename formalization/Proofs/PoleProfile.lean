module

public import Statement
public import Proofs.PoleScaling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth dependence of the endpoint logarithms on a single normalized gap -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

variable {s : ℝ}

theorem total_zero (d : Fin k → ℝ) (i : Fin k) : total d i 0 = 1 := by simp [total]

theorem profile_zero (d : Fin k → ℝ) (i : Fin k) (s : ℝ) :
    profile s d i 0 = ∑ j ∈ Finset.univ.erase i, power s j * Real.log (d j) := by
  simp only [profile,zero_add,total_zero,Real.log_one,mul_zero,add_zero]

theorem profile_cd (hd : ∀ j, j ≠ i → 0 < d j) (s : ℝ) :
    ContDiffAt ℝ ∞ (profile s d i) 0 := by
  have hn (j) (hj : j ∈ Finset.univ.erase i) : (0:ℝ)+d j ≠ 0 := by
    rw [zero_add]
    exact (hd j (Finset.mem_erase.mp hj).1).ne'
  have ht : ContDiffAt ℝ ∞ (total d i) 0 := by
    apply ContDiffAt.add contDiffAt_const
    exact ContDiffAt.sum fun j hj =>
      contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) (hn j hj)
  have hu : total d i 0 ≠ 0 := by rw [total_zero]; exact one_ne_zero
  exact (ContDiffAt.sum fun j hj =>
    contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).log (hn j hj))).add
      (contDiffAt_const.mul (ht.log hu))

theorem profile_lip (hd : ∀ j, j ≠ i → 0 < d j) (s : ℝ) :
    ∃ C > 0, ∃ r > 0, ∀ x, |x| < r → |profile s d i x - profile s d i 0| ≤ C*|x| := by
  obtain ⟨C,S,hS,hC⟩ := ((profile_cd hd s).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨C+1,by positivity,r,hr,fun x hx => ?_⟩
  have hh := hC.dist_le_mul x (hs (by simpa [Metric.mem_ball,Real.dist_eq] using hx))
    _ (mem_of_mem_nhds hS)
  rw [Real.dist_eq,Real.dist_eq,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

end Pole
end ReturnLaws
