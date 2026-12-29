module

public import Statement
public import Proofs.ModelArea

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Two scalar contributions on a finite-order piece -/

namespace FiniteOrder
variable {n k p r : ℕ} {D : Blocks n k} {a b c e M s t u v A B : ℝ}

def endK (c : ℝ) := Real.exp 1 * widthK c

theorem endK_pos (hc : 0 < c) : 0 < endK c := mul_pos (Real.exp_pos _) (widthK_pos hc)

theorem short_left (he : 0 < e) (hc : 0 < c) (r : ℕ) (d : Bool) (huv : u ≤ v) :
    fromLeft (model r c u v d) e u v ≤ endK c * lengthScale r e := by
  rw [endK,mul_assoc]
  exact integral_discount (model_cont _ _ _ _ _).continuousOn
    (fun _ hx => model_nonneg hc r d hx) he (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    (mul_pos (widthK_pos hc) (length_pos _ he)) (model_width huv he hc _ _)

theorem short_right (he : 0 < e) (hc : 0 < c) (r : ℕ) (d : Bool) (huv : u ≤ v) :
    toRight (model r c u v d) e v u ≤ endK c * lengthScale r e := by
  rw [endK,mul_assoc]
  exact discount_integral (model_cont _ _ _ _ _).continuousOn
    (fun _ hx => model_nonneg hc r d hx) he (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    (mul_pos (widthK_pos hc) (length_pos _ he)) (model_width huv he hc _ _)

theorem directed_step (hd : D.Bounded a b M M) (hr : 1 ≤ r) (hc : 0 < c)
    (he : 0 < e) (hl : 1 ≤ logScale e) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc s b) (hv : v ∈ Icc u b) (h : directed D r c u v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : pathBound D e s b p A)
    (hb : ∀ q : ℕ, p = q+1 → pathBound D e s b q B)
    (f : Fin (p+2) → Fin k) (hf : Blocks.changes f) :
    cost D.gap e s (p+1) f v ≤ cost D.gap e s (p+1) f u +
      (endK c * lengthScale r e * A +
        areaK a b c * (lengthScale r e^2 * logFactor r e) * B) := by
  obtain ⟨i,d,hm⟩ := h
  let j := f (Fin.last (p+1))
  let f' := fun i : Fin (p+1) => f i.castSucc
  let φ := model r c u v d
  have cf : ContinuousOn φ (Icc u v) := (model_cont _ _ _ _ _).continuousOn
  have sub := Icc_subset_Icc (hs.1.trans hu.1) hv.2
  have cc := (cost_cont hd.cGap e hs p f').mono sub
  have hv' := sub (right_mem_Icc.mpr hv.1)
  have cd := (discount_rev_cont (hd.cGap j) e hv').mono sub
  have hci := (cd.fun_mul cc).intervalIntegrable_of_Icc (μ := volume) hv.1
  have harea := model_area hr he hc hl hv.1 (sub_le_sub hv.2 (hs.1.trans hu.1)) d
  apply (cost_increment hd.cGap D.gap_nonneg he hs hu hv p f).trans
  apply add_le_add le_rfl
  obtain ⟨hf',hne⟩ := (Blocks.changes_iff f).mp hf
  by_cases hj : j = i
  · have hprev : f' (Fin.last p) ≠ i := hj ▸ hne.symm
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (short_right he hc r d hv.1) hA)
      (mul_le_mul_of_nonneg_right harea hB))
    apply le_trans _ (integrated_bridge cf cc e hv.1 ?_)
    · apply intervalIntegral.integral_mono_on hv.1 hci (cc.intervalIntegrable_of_Icc hv.1)
      intro x hx
      exact mul_le_of_le_one_left (cost_nonneg _ _ (hu.1.trans hx.1) _ _)
        (discount_le_one he hx.2 (fun _ _ => D.gap_nonneg _ _))
    intro x hx
    have rng := Icc_subset_Icc (le_refl u) hx.2
    exact cost_bridge_bound hd he hs hu ⟨hx.1,hx.2.trans hv.2⟩ f' hf' hA hB ha hb
      (cf.mono rng) (fun y hy => hm _ hprev y (rng hy))
  apply le_add_of_le_of_nonneg _ (mul_nonneg ((area_nonneg _ _ hv.1).trans harea) hB)
  have bound := (discount_envelope cf ((hd.cGap j).mono sub) he hv.1 (hm j hj)).trans
    (short_left he hc r d hv.1)
  apply le_trans _ (mul_le_mul_of_nonneg_right bound hA)
  rw [fromLeft,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on hv.1 hci ((cd.intervalIntegrable_of_Icc hv.1).mul_const A)
  intro x hx
  exact mul_le_mul_of_nonneg_left (ha x ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩ _ hf')
    (discount_pos _ _ _ _).le


variable {N : ℕ}

def uniform (D : Blocks n k) (r : ℕ) (c : ℝ) (N : ℕ) (a b : ℝ) :=
  OnPairs a b fun s t => Subdivide (directed D r c) N s t

theorem full_step (hd : D.Bounded a b M M) (hr : 1 ≤ r) (hc : 0 < c)
    (he : 0 < e) (hl : 1 ≤ logScale e) (hs : s ∈ Icc a b)
    (hu : uniform D r c N a b) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : pathBound D e s b p A)
    (hb : ∀ q : ℕ, p = q+1 → pathBound D e s b q B) :
    pathBound D e s b (p+1) ((N:ℝ) *
      (endK c * lengthScale r e * A + areaK a b c * (lengthScale r e^2 * logFactor r e) * B)) := by
  intro t ht f hf
  have init : cost D.gap e s (p+1) f s = 0 := by rw [cost,intervalIntegral.integral_same]
  have h1 := endK_pos hc
  have h2 := areaK_pos (hs.1.trans hs.2) hc
  have h3 := length_pos r he
  have h4 := one_pos.trans_le (logFactor_ge r hl)
  apply le_trans _ (le_of_eq (zero_add _))
  rw [← init]
  exact hu _ hs _ ht (cost D.gap e s (p+1) f) _ (by positivity)
    (fun _ _ hx hxy hy h => directed_step hd hr hc he hl hs
      ⟨hx,hxy.le.trans (hy.trans ht.2)⟩ ⟨hxy.le,hy.trans ht.2⟩ h hA hB ha hb f hf)

end FiniteOrder
end ReturnLaws
