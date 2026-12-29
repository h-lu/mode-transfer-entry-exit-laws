module

public import Statement
public import Proofs.PairedCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Bounds on remainders of the actual path sum -/

theorem small_pos : Small (fun e => 0 < e) := self_mem_nhdsWithin

theorem geometric_half {E : Type} [NormedAddCommGroup E] {v : E} {f : ℕ → E}
    (h : HasSum f v) {A q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hhalf : q ≤ 1/2)
    (hc : ∀ p, ‖f p‖ ≤ A * q^p) : ‖v‖ ≤ 2 * A := by
  have hsum := (hasSum_geometric_of_lt_one hq (by linarith : q < 1)).mul_left A
  apply (h.norm_le_of_bounded hsum hc).trans
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)).mpr
    (by linarith)) ha

namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {D : Blocks n k} {a b e s t M L C w : ℝ}

theorem tail_hasSum (h : HasSum (fun p => D.M e p t s) (D.V e t s)) (N : ℕ) :
    HasSum (fun p => D.M e (p+(N+1)) t s) (D.tail e N t s) := by
  apply (hasSum_nat_add_iff (f := fun p => D.M e p t s) (N+1)).mpr
  rwa [tail,partialSum,sub_add_cancel]

theorem first_tail (D : Blocks n k) (e t s : ℝ) :
    D.tail e 0 t s = D.V e t s - D.M e 0 t s := by simp [tail,partialSum]

theorem tail_bound (h : HasSum (fun p => D.M e p t s) (D.V e t s))
    (N : ℕ) {A q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hhalf : q ≤ 1/2)
    (hc : ∀ p, ‖D.M e (p+(N+1)) t s‖ ≤ A * q^p) :
    ‖D.tail e N t s‖ ≤ 2 * A :=
  geometric_half (tail_hasSum h N) ha hq hhalf hc

theorem first_tail_bound (h : HasSum (fun p => D.M e p t s) (D.V e t s))
    (hc : ∀ p : ℕ, ‖D.M e p t s‖ ≤ C^(p+1) * w^((p+1)/2) / (p/2).factorial)
    (hC : 0 < C) (hw : 0 ≤ w) (hw' : w ≤ 1) (hhalf : C * Real.sqrt w ≤ 1/2) :
    ‖D.V e t s - D.M e 0 t s‖ ≤ 2 * (C * (C * Real.sqrt w)) := by
  rw [← first_tail]
  apply tail_bound h 0 (by positivity) (by positivity) hhalf
  intro p
  apply (hc _).trans
  apply (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
  have hs := Real.sqrt_nonneg w
  have hs' : Real.sqrt w ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa)
  have hpow : w^((p+1+1)/2) ≤ Real.sqrt w ^ (p+1) := by
    calc
      _ = (Real.sqrt w)^ (2*((p+1+1)/2)) := by rw [pow_mul,Real.sq_sqrt hw]
      _ ≤ _ := pow_le_pow_of_le_one hs hs' (by omega)
  apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C^(p+1+1))).trans
  rw [mul_pow,pow_succ,pow_succ,pow_succ]
  exact le_of_eq (by ring)


theorem many_sufficient (hk : 2 ≤ k) (hab : a < b) (M : ℝ) (hL : 0 < L)
    (f : Fin n → Fin k) (r : ℝ → Fin k → ℝ → ℝ)
    (hw : Tendsto (fun e => pairWidth a b e (r e)) (𝓝[>] 0) (𝓝 0)) :
    ∀ tol > 0, Small fun e => ∀ D : Blocks n k, D.label = f → D.rate = r e →
      D.Bounded a b M L → OnPairs a b fun s t => ‖D.V e t s - D.M e 0 t s‖ < tol := by
  let C := manyK k a b L
  have hC : 0 < C := manyK_pos (by omega) _ _ _
  have ht : Tendsto (fun e => C * Real.sqrt (pairWidth a b e (r e))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hw.sqrt.const_mul C
  have ht' : Tendsto (fun e => 2 * (C * (C * Real.sqrt (pairWidth a b e (r e)))))
      (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using (ht.const_mul C).const_mul 2
  intro tol htol
  unfold Small
  filter_upwards [self_mem_nhdsWithin,hw.eventually_lt_const one_pos,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),ht'.eventually_lt_const htol]
    with e he hw1 hhalf htol'
  intro D _ hr hD s hs t ht
  have ep : 0 < e := he
  rw [← hr] at hw1 hhalf htol'
  exact (first_tail_bound (hD.hasSum_M ep.ne' hs ⟨hs.1.trans ht.1,ht.2⟩)
    ((hD.many_upper hk hab hL ep).2 s hs t ht) hC (hD.pairWidth_pos hk hab ep).le
    hw1.le hhalf.le).trans_lt htol'

end Blocks
end ReturnLaws
