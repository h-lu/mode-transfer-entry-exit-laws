module

public import Statement
public import Proofs.TripleGauge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar coefficients at one, two and three changes -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

def one (e d : ℝ) (i : Fin 3) := step e d i 0 (fun _ => 1)
def two (e d : ℝ) (i j : Fin 3) := step e d j i (one e d i)
def three (e d : ℝ) (i j : Fin 3) := step e d 2 j (two e d i j)

theorem cw (e d : ℝ) (i j : Fin 3) : Continuous (weight e d i j) :=
  (weight_cont e i j).comp (continuous_const.prodMk continuous_id)

theorem cstep {f : ℝ → ℝ} (cf : Continuous f) (e d : ℝ) (i j : Fin 3) :
    Continuous (step e d i j f) :=
  intervalIntegral.continuous_primitive ((cw e d i j).fun_mul cf).intervalIntegrable _

theorem cone (e d : ℝ) (i : Fin 3) : Continuous (one e d i) :=
  cstep continuous_const _ _ _ _

theorem ctwo (e d : ℝ) (i j : Fin 3) : Continuous (two e d i j) :=
  cstep (cone _ _ _) _ _ _ _

theorem step_const (e d : ℝ) (i j : Fin 3) (c : ℝ) (f : ℝ → ℝ) :
    step e d i j (fun x => c * f x) = fun x => c * step e d i j f x := by
  ext x
  unfold step
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _

theorem step_add (e d : ℝ) (i j : Fin 3) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    step e d i j (fun x => f x + g x) = fun x => step e d i j f x + step e d i j g x := by
  ext x
  unfold step
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (((cw _ _ _ _).mul cf).intervalIntegrable _ _)
    (((cw _ _ _ _).mul cg).intervalIntegrable _ _)

theorem path_one (B : Op 3) (e d : ℝ) (i : Fin 3) :
    path B e d 1 i = fun x => mat B i 0 * one e d i x := by
  ext x
  rw [path,Fin.sum_univ_three]
  have h (j : Fin 3) (hj : j ≠ 0) : step e d i j (path B e d 0 j) x = 0 := by
    simp [step,path,hj]
  rw [h 1 (by decide),h 2 (by decide),mul_zero,mul_zero,add_zero,add_zero]
  simp [one,step,path]


theorem step_zero (e d : ℝ) (i j : Fin 3) (x : ℝ) :
    step e d i j (fun _ => 0) x = 0 := by simp [step]

theorem path_two (hB : Coupled B) (e d : ℝ) (i : Fin 3) :
    path B e d 2 i = fun x =>
      mat B i 1 * mat B 1 0 * two e d 1 i x + mat B i 2 * mat B 2 0 * two e d 2 i x := by
  ext x
  rw [path,Fin.sum_univ_three]
  simp only [path_one,step_const,step_zero,hB 0,zero_mul,mul_zero,zero_add,two,mul_assoc]

theorem path_three (hB : Coupled B) (e d x : ℝ) :
    path B e d 3 2 x =
      mat B 2 0 * (mat B 0 1 * mat B 1 0) * three e d 1 0 x +
      mat B 2 0 * (mat B 0 2 * mat B 2 0) * three e d 2 0 x +
      mat B 2 1 * (mat B 1 2 * mat B 2 0) * three e d 2 1 x := by
  rw [path,Fin.sum_univ_three,hB 2,zero_mul,add_zero,path_two hB,path_two hB]
  have ht (i j : Fin 3) (c : ℝ) : Continuous (fun x => c * two e d i j x) :=
    continuous_const.mul (ctwo _ _ _ _)
  rw [step_add _ _ _ _ (ht 1 0 _) (ht 2 0 _),step_add _ _ _ _ (ht 1 1 _) (ht 2 1 _)]
  simp only [step_const,step_zero,hB 1,zero_mul,zero_add,three]
  ring

def barrier (e d : ℝ) := Real.exp (-((max d 0)^2)/e)

theorem first_two (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hd : |d| ≤ 1/4) (e : ℝ) :
    partialD B v e d 2 =
      mat B 2 0 * (barrier e d * one e d 2 v) + P B * (barrier e d * two e d 1 2 v) := by
  have ht := right_mem_Icc.mpr (entry_lt hv).le
  unfold partialD
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [coeff_eq hB hv' hd e _ _ ht,path_one,path_two hB,gauge_end hd hv,hB 2]
  simp [path,P,barrier]
  ring

theorem third (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hd : |d| ≤ 1/4) (e : ℝ) :
    partialD B v e d 3 = partialD B v e d 2 + barrier e d * path B e d 3 2 v := by
  unfold partialD barrier
  rw [Finset.sum_range_succ,coeff_eq hB hv' hd e 3 2 (right_mem_Icc.mpr (entry_lt hv).le),
    gauge_end hd hv]

end Triple
end ReturnLaws
