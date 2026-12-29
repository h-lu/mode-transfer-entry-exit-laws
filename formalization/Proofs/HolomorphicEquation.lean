module

public import Statement
public import Proofs.HolomorphicPrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Holomorphic continuation of the linear initial value problem -/

namespace Holomorphic
open Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {U : Set ℂ} {a x : ℂ}
variable {A : ℂ → E →L[ℂ] E} {K R : ℝ}

def term (A : ℂ → E →L[ℂ] E) (a : ℂ) (v : E) : ℕ → ℂ → E
  | 0 => fun _ => v
  | n+1 => along a (fun z => A z (term A a v n z))

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
@[simp] theorem term_start (A : ℂ → E →L[ℂ] E) (a : ℂ) (v : E) (n : ℕ) :
    term A a v (n+1) a = 0 := by rw [term,along_self]

theorem term_step (hU : Convex ℝ U) (ho : IsOpen U) (ha : a ∈ U)
    (hA : DifferentiableOn ℂ A U) (v : E) (n : ℕ) (hx : x ∈ U) :
    HasDerivAt (term A a v (n+1)) (A x (term A a v n x)) x := by
  have hd : ∀ j, DifferentiableOn ℂ (term A a v j) U := by
    intro j
    induction j with
    | zero => rw [term]; exact differentiableOn_const _
    | succ j ih =>
      rw [term]
      exact fun z hz =>
        (along_deriv hU ho ha hz (hA.clm_apply ih)).differentiableAt.differentiableWithinAt
  rw [term]
  exact along_deriv hU ho ha hx (hA.clm_apply (hd n))

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem term_bound (hU : Convex ℝ U) (ha : a ∈ U)
    (hA : ∀ x ∈ U, ‖A x‖ ≤ K) (v : E) (n : ℕ) (hx : x ∈ U) :
    ‖term A a v n x‖ ≤ ‖v‖ * (K * ‖x-a‖)^n / (n.factorial : ℝ) := by
  have hk := (norm_nonneg _).trans (hA a ha)
  induction n generalizing x with
  | zero => simp [term]
  | succ n ih =>
    rw [term,along]
    let C := ‖x-a‖ * (K * (‖v‖ * (K * ‖x-a‖)^n / (n.factorial : ℝ)))
    calc
      _ ≤ C * (|(1:ℝ)-0|^(n+1)/(n+1:ℝ)) := by
        apply Volterra.integral_power_bound
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hp := point_mem hU ha hx ht
        rw [norm_smul]
        apply (mul_le_mul_of_nonneg_left (((A _).le_opNorm _).trans
          (mul_le_mul (hA _ hp) (ih hp) (norm_nonneg _) hk)) (norm_nonneg _)).trans
        rw [point,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,sub_zero]
        unfold C
        simp only [mul_pow]
        exact le_of_eq (by ring)
      _ = _ := by
        unfold C
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        simp only [sub_zero,abs_one,one_pow,pow_succ]
        field_simp

omit [IsScalarTower ℝ ℂ E] in
theorem term_summable (hU : Convex ℝ U) (ha : a ∈ U)
    (hA : ∀ x ∈ U, ‖A x‖ ≤ K) (v : E) (hx : x ∈ U) :
    Summable (fun n => term A a v n x) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((Real.summable_pow_div_factorial (K * ‖x-a‖)).mul_left ‖v‖)
  intro j
  rw [← mul_div_assoc]
  exact term_bound hU ha hA v j hx

theorem solve (hU : Convex ℝ U) (ho : IsOpen U) (ha : a ∈ U)
    (hA : DifferentiableOn ℂ A U) (hb : ∀ x ∈ U, ‖A x‖ ≤ K)
    (hR : ∀ x ∈ U, ‖x-a‖ ≤ R) (v : E) :
    ∃ Y : ℂ → E, Y a = v ∧ ∀ x ∈ U, HasDerivAt Y (A x (Y x)) x := by
  let Y := fun x => ∑' n, term A a v n x
  have ht (x : ℂ) (hx : x ∈ U) : Y x = v + ∑' n, term A a v (n+1) x := by
    exact (term_summable hU ha hb v hx).tsum_eq_zero_add
  refine ⟨Y,by rw [ht a ha]; simp,?_⟩
  intro x hx
  have hk := (norm_nonneg _).trans (hb a ha)
  have hu := ((Real.summable_pow_div_factorial (K*R)).mul_left ‖v‖).mul_left K
  have hh : ∀ n : ℕ, ∀ z ∈ U,
      ‖A z (term A a v n z)‖ ≤ K * (‖v‖ * ((K*R)^n / (n.factorial : ℝ))) := by
    intro n z hz
    apply ((A z).le_opNorm _).trans
    apply mul_le_mul (hb _ hz) _ (norm_nonneg _) hk
    apply (term_bound hU ha hb v n hz).trans
    rw [← mul_div_assoc]
    gcongr
    exact hR z hz
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => term A a v (n+1) z)
    (g' := fun n z => A z (term A a v n z))
    hu ho hU.isPreconnected (fun n z hz => term_step hU ho ha hA v n hz) hh ha
      (by simp) hx
  rw [← (A x).map_tsum (term_summable hU ha hb v hx)] at hd
  exact (hd.const_add v).congr_of_eventuallyEq
    (Eventually.mono (ho.eventually_mem hx) ht)

end Holomorphic
end ReturnLaws
