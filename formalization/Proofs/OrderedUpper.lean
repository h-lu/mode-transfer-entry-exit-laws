module

public import Statement
public import Proofs.Jump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform finite-order bounds with the true remainder -/

variable {n k : ℕ} {D : Blocks n k} {a b s t e M L C q : ℝ}

theorem Blocks.Bounded.geometric_bounds (hd : D.Bounded a b M L) (he : e ≠ 0)
    (hc : 0 < C) {z : ℕ → ℝ} (hn : ∀ p, 0 ≤ z p)
    (hm : OnPairs a b fun s t => ∀ p : ℕ, D.mass e p t s ≤ C^(p+1) * z p)
    (hq : 0 ≤ q) (hs : C*q ≤ 1/2) (hr : ∀ p, z (p+1) ≤ q*z p) :
    D.Bounds a b e C 2 z True := by
  intro s hs' t ht p
  have ht' : t ∈ Icc a b := ⟨hs'.1.trans ht.1,ht.2⟩
  refine ⟨hm s hs' t ht p,fun _ => ?_⟩
  rw [mul_assoc]
  apply Blocks.tail_bound (hd.hasSum_M he hs' ht') p (mul_nonneg (by positivity) (hn _))
    (mul_nonneg hc.le hq) hs
  intro j
  apply ((hd.norm_M e hs' ht' ht.1 _).trans (hm s hs' t ht _)).trans
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+(p+1) = (j+(p+1))+1 by omega]
    calc
      _ ≤ C^(j+(p+1)+1+1) * (q * z (j+(p+1))) :=
        mul_le_mul_of_nonneg_left (hr _) (by positivity)
      _ = (C^(j+(p+1)+1) * z (j+(p+1))) * (C*q) := by rw [pow_succ]; ring
      _ ≤ _ := by
        rw [pow_succ (C*q),← mul_assoc _ ((C*q)^j)]
        exact mul_le_mul_of_nonneg_right ih (mul_nonneg hc.le hq)

namespace FiniteOrder

theorem upper {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) (a b : ℝ) (hab : a < b)
    (M : ℝ) (hM : 0 < M) (c : ℝ) (hc : 0 < c) :
    ∃ C > 0, Small fun e => ∀ D : Blocks n k, D.Bounded a b M M → D.FiniteType r a b M c →
      D.Series a b e ∧ D.Bounds a b e C 2 (jumpScale r e) True := by
  obtain ⟨N,hN⟩ := subdivision hab hM hc n k r
  let d := dropC (c/2) r
  let C := sumK k N a b d M
  have dp : 0 < d := dropC_pos (by positivity) r
  have cp : 0 < C := sumK_pos _ _ _ _ _ _
  have small := (length_log_small r).const_mul C
  rw [mul_zero] at small
  refine ⟨C,cp,?_⟩
  unfold Small
  filter_upwards [self_mem_nhdsWithin,logScale_tendsto.eventually (eventually_ge_atTop 1),
    small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with e he hl hhalf
  have ep : 0 < e := he
  intro D hd hf
  have hu : uniform D r d N a b := hN D hd hf
  exact ⟨hd.series hM ep,hd.geometric_bounds ep.ne' cp (jump_nonneg r ep hl)
    (fun _ hs _ ht p => mass_bound hd hr dp hM ep hl hs ht hu p)
    (mul_nonneg (length_pos r ep).le (zero_le_one.trans hl)) hhalf.le (jump_ratio r ep hl)⟩

end FiniteOrder
end ReturnLaws
