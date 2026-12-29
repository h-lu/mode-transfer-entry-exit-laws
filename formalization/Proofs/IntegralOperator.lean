module

public import Statement
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The Volterra operator and its analytic inverse on the full path space -/

namespace Volterra
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {a b : ℝ}

def work (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) (x : ℝ) :=
  let t := projIcc a b (s.property.1.trans s.property.2) x
  A t (u t)

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem work_cont (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) :
    Continuous (work s A u) :=
  (A.continuous.comp continuous_projIcc).clm_apply (u.continuous.comp continuous_projIcc)

def integrate (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) : C(Icc a b,E) where
  toFun x := ∫ t in (s:ℝ)..(x:ℝ), work s A u t
  continuous_toFun := (continuousOn_iff_continuous_domRestrict (s := Icc a b)
    (f := fun x => ∫ t in (s:ℝ)..x, work s A u t)).mp
    (fun _ hx => (primitive (work_cont s A u).continuousOn s.property hx).continuousWithinAt)

def bilinear (s : Icc a b) : C(Icc a b,E →L[𝕜] E) →ₗ[𝕜] C(Icc a b,E) →ₗ[𝕜] C(Icc a b,E) := by
  refine LinearMap.mk₂ 𝕜 (integrate s) ?_ ?_ ?_ ?_
  · intro A B u
    ext x
    exact intervalIntegral.integral_add ((work_cont s A u).intervalIntegrable _ _)
      ((work_cont s B u).intervalIntegrable _ _)
  · intro c A u
    ext x
    exact intervalIntegral.integral_smul c (work s A u)
  · intro A u v
    ext x
    change (∫ t in (s:ℝ)..(x:ℝ), work s A (u+v) t) = _
    have he (t) : work s A (u+v) t = work s A u t + work s A v t := by simp [work]
    simp_rw [he]
    exact intervalIntegral.integral_add ((work_cont s A u).intervalIntegrable _ _)
      ((work_cont s A v).intervalIntegrable _ _)
  · intro c A u
    ext x
    change (∫ t in (s:ℝ)..(x:ℝ), work s A (c • u) t) = _
    have he (t) : work s A (c • u) t = c • work s A u t := by simp [work]
    simp_rw [he]
    exact intervalIntegral.integral_smul c (work s A u)

theorem abs_dist (s x : Icc a b) : |(x:ℝ)-s| ≤ b-a :=
  abs_le.mpr ⟨by linarith [s.property.2,x.property.1],by linarith [s.property.1,x.property.2]⟩

def operator (s : Icc a b) : C(Icc a b,E →L[𝕜] E) →L[𝕜] C(Icc a b,E) →L[𝕜] C(Icc a b,E) := by
  refine LinearMap.mkContinuous₂ (𝕜 := 𝕜) (𝕜₂ := 𝕜) (𝕜₃ := 𝕜) (σ₂₃ := RingHom.id 𝕜)
    (σ₁₃ := RingHom.id 𝕜) (E := C(Icc a b,E →L[𝕜] E)) (F := C(Icc a b,E))
    (G := C(Icc a b,E)) (bilinear s) (b-a) ?_
  intro A u
  have hab := s.property.1.trans s.property.2
  have hp := sub_nonneg.mpr hab
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖∫ t in (s:ℝ)..(x:ℝ), work s A u t‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖A‖*‖u‖) ?_).trans
  · exact (mul_le_mul_of_nonneg_left (abs_dist s x) (by positivity : 0 ≤ ‖A‖*‖u‖)).trans_eq
      (by ring)
  · intro t _
    let y := projIcc a b hab t
    exact ((A y).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm y)
      (u.norm_coe_le_norm y) (norm_nonneg (u y)) (norm_nonneg A))

theorem operator_apply (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) (x : Icc a b) :
    operator s A u x = ∫ t in (s:ℝ)..(x:ℝ), work s A u t := rfl

theorem powers (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) (j : ℕ)
    (x : Icc a b) : ‖(operator s A ^ j) u x‖ ≤
      ‖u‖ * (‖A‖ * |(x:ℝ)-s|)^j / (j.factorial : ℝ) := by
  induction j generalizing x with
  | zero => simpa using u.norm_coe_le_norm x
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,operator_apply]
    calc
      _ ≤ (‖A‖ * (‖u‖ * ‖A‖^j / (j.factorial : ℝ))) *
          (|(x:ℝ)-s|^(j+1) / (j+1 : ℝ)) := by
        apply integral_power_bound
        intro t ht
        have ht' := uIcc_subset_Icc s.property x.property ht
        let y : Icc a b := ⟨t,ht'⟩
        unfold work
        simp only [projIcc_of_mem _ ht']
        apply ((A y).le_opNorm _).trans
        apply (mul_le_mul (A.norm_coe_le_norm y) (ih y) (norm_nonneg _) (norm_nonneg _)).trans
        dsimp only [y]
        rw [mul_pow]
        exact le_of_eq (by ring)
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_mul_eq_div_div,mul_pow,pow_succ]
        ring

theorem op_sum (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) :
    Summable (fun i : ℕ => operator s A ^ i) := by
  have hab := sub_nonneg.mpr (s.property.1.trans s.property.2)
  refine Summable.of_norm (f := fun i : ℕ => operator s A ^ i) ?_
  refine Summable.of_nonneg_of_le (fun j : ℕ => norm_nonneg (operator s A ^ j)) ?_
    (Real.summable_pow_div_factorial (‖A‖ * (b-a)))
  intro j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  apply (powers s A u j x).trans
  rw [mul_comm _ ‖u‖,← mul_div_assoc]
  gcongr
  exact abs_dist _ _

theorem unit_of_power_sum {R : Type} [NormedRing R] (x : R)
    (h : Summable (fun i : ℕ => x ^ i)) : IsUnit (1-x) := by
  have hs := h.tsum_eq_zero_add
  rw [pow_zero] at hs
  refine ⟨⟨1-x,∑' i : ℕ, x^i,?_,?_⟩,rfl⟩
  · rw [sub_mul,one_mul,← h.tsum_mul_left]
    simp_rw [← pow_succ']
    exact sub_eq_iff_eq_add.mpr hs
  · rw [mul_sub,mul_one,← h.tsum_mul_right]
    simp_rw [← pow_succ]
    exact sub_eq_iff_eq_add.mpr hs

theorem invertible (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) :
    IsUnit (1 - operator s A) :=
  unit_of_power_sum (operator s A) (op_sum s A)

def response (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) :
    C(Icc a b,E) →L[𝕜] C(Icc a b,E) := Ring.inverse (1 - operator s A)

theorem response_analytic (s : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) :
    AnalyticAt 𝕜 (response s) A := by
  have hi := analyticAt_inverse (𝕜 := 𝕜) (A := C(Icc a b,E) →L[𝕜] C(Icc a b,E)) (invertible s A).unit
  exact hi.comp (f := fun B => 1-operator s B) (analyticAt_const.sub
    (ContinuousLinearMap.analyticAt (E := C(Icc a b,E →L[𝕜] E))
      (F := C(Icc a b,E) →L[𝕜] C(Icc a b,E)) (𝕜 := 𝕜) (operator s) A))

theorem response_eq (s x : Icc a b) (A : C(Icc a b,E →L[𝕜] E)) (u : C(Icc a b,E)) :
    response s A u x = u x + ∫ t in (s:ℝ)..(x:ℝ), work s A (response s A u) t := by
  have h : (1 - operator s A) * response s A = 1 :=
    Ring.mul_inverse_cancel _ (invertible s A)
  have heq := congrArg (fun B : C(Icc a b,E) →L[𝕜] C(Icc a b,E) => B u x) h
  exact sub_eq_iff_eq_add.mp heq

end Volterra
end ReturnLaws
