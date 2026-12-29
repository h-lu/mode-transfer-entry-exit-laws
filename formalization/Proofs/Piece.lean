module

public import Statement
public import Proofs.Increment

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## One step of the paired recurrence on each piece -/
variable {n k h H : ℕ} {D : Blocks n k} {T : Leaders k h}
variable {a b e s t u v M L A B : ℝ} {p : ℕ}

def pathBound (D : Blocks n k) (e s b : ℝ) (p : ℕ) (A : ℝ) :=
  ∀ t ∈ Icc s b, ∀ f : Fin (p+1) → Fin k, Blocks.changes f → cost D.gap e s p f t ≤ A

theorem cost_bridge_bound (hd : D.Bounded a b M L)
    (he : 0 < e) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b)
    (f : Fin (p+1) → Fin k) (hf : Blocks.changes f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : pathBound D e s b p A)
    (hb : ∀ q : ℕ, p = q+1 → pathBound D e s b q B)
    {r : ℝ → ℝ} (cr : ContinuousOn r (Icc u v))
    (hr : ∀ x ∈ Icc u v, r x ≤ D.gap (f (Fin.last p)) x) :
    cost D.gap e s p f v ≤ discount r e v u * A + fromLeft r e u v * B := by
  have cz := (hd.cGap (f (Fin.last p))).mono (Icc_subset_Icc (hs.1.trans hu.1) hv.2)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_right (discount_le_discount cr cz he hv.1 hr) hA)
    (mul_le_mul_of_nonneg_right (discount_envelope cr cz he hv.1 hr) hB))
  apply cost_bridge hd.cGap e hs hu hv p f (ha _ hu _ hf) hB
  intro q hq x hx
  subst p
  exact hb q rfl x ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩ _ ((Blocks.changes_iff f).mp hf).1

namespace Leaders.Valid

theorem B_nonneg (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (hab : a ≤ b) (he : 0 < e) : 0 ≤ T.Bstar D e :=
  le_trans (by positivity) (ht.w_area hk hd hab he)

theorem off_lead (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (he : 0 < e) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b)
    (i : Fin h) (hlo : T.lo i ≤ u) (hhi : v ≤ T.hi i) (j : Fin k) (hj : j ≠ T.lead i)
    (f : Fin (p+1) → Fin k) (hf : Blocks.changes f)
    (hA : 0 ≤ A) (ha : pathBound D e s b p A) :
    (∫ x in u..v, discount (D.gap j) e v x * cost D.gap e s p f x) ≤
      Real.exp 1 * T.w D e * A := by
  have hw := ht.w_pos hk hd (hs.1.trans hs.2) he
  have sub := Icc_subset_Icc (hs.1.trans hu.1) hv.2
  have hv' : v ∈ Icc a b := ⟨(hs.1.trans hu.1).trans hv.1,hv.2⟩
  have c := ht.cGap hk hd i
  have cx := c.mono (Icc_subset_Icc hlo hhi)
  have bound := integral_discount c (fun _ _ => T.g_nonneg D hk i _) he
    ⟨hlo,hv.1.trans hhi⟩ ⟨hv.1,hhi⟩ hw (T.le_w D e i)
  apply le_trans _ (mul_le_mul_of_nonneg_right bound hA)
  rw [← intervalIntegral.integral_mul_const]
  have cg := discount_rev_cont (hd.cGap j) e hv'
  apply intervalIntegral.integral_mono_on hv.1
    (((cg.mul (cost_cont hd.cGap e hs p f)).mono sub).intervalIntegrable_of_Icc hv.1)
    (((discount_rev_cont cx e (right_mem_Icc.mpr hv.1)).intervalIntegrable_of_Icc hv.1).mul_const _)
  intro x hx
  have rng := Icc_subset_Icc hx.1 (le_refl v)
  exact mul_le_mul
    (discount_le_discount (cx.mono rng) ((hd.cGap j).mono (rng.trans sub)) he hx.2
      (fun _ _ => T.g_le D hk hj _))
    (ha x ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩ f hf)
    (cost_nonneg _ _ (hu.1.trans hx.1) _ _) (discount_pos _ _ _ _).le


theorem return_to_lead (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (he : 0 < e) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b)
    (i : Fin h) (hlo : T.lo i ≤ u) (hhi : v ≤ T.hi i) (j : Fin k)
    (f : Fin (p+1) → Fin k) (hf : Blocks.changes f) (hne : f (Fin.last p) ≠ T.lead i)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : pathBound D e s b p A)
    (hb : ∀ q : ℕ, p = q+1 → pathBound D e s b q B) :
    (∫ x in u..v, discount (D.gap j) e v x * cost D.gap e s p f x) ≤
      Real.exp 1 * T.w D e * A + T.Bstar D e * B := by
  have hw := ht.w_pos hk hd (hs.1.trans hs.2) he
  have sub := Icc_subset_Icc (hs.1.trans hu.1) hv.2
  have hv' : v ∈ Icc a b := ⟨(hs.1.trans hu.1).trans hv.1,hv.2⟩
  have c := ht.cGap hk hd i
  have cx := c.mono (Icc_subset_Icc hlo hhi)
  have cc := (cost_cont hd.cGap e hs p f).mono sub
  have hg := fun (x : ℝ) (_ : x ∈ Icc (T.lo i) (T.hi i)) => T.g_nonneg D hk i x
  have hu' : u ∈ Icc (T.lo i) (T.hi i) := ⟨hlo,hv.1.trans hhi⟩
  have h1 := discount_integral c hg he hu' ⟨hv.1,hhi⟩ hw (T.le_w D e i)
  have h2 := (area_mono c e hu' ⟨hv.1,hhi⟩).trans (T.le_B D e i)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right h1 hA)
    (mul_le_mul_of_nonneg_right h2 hB))
  apply le_trans _ (integrated_bridge cx cc e hv.1 ?_)
  · have cd := (discount_rev_cont (hd.cGap j) e hv').mono sub
    apply intervalIntegral.integral_mono_on hv.1
      ((cd.mul cc).intervalIntegrable_of_Icc hv.1) (cc.intervalIntegrable_of_Icc hv.1)
    intro x hx
    exact mul_le_of_le_one_left (cost_nonneg _ _ (hu.1.trans hx.1) _ _)
      (discount_le_one he hx.2 (fun _ _ => D.gap_nonneg _ _))
  intro x hx
  exact cost_bridge_bound hd he hs hu ⟨hx.1,hx.2.trans hv.2⟩ f hf hA hB ha hb
    (cx.mono (Icc_subset_Icc le_rfl hx.2)) (fun _ _ => T.g_le D hk hne _)


theorem path_step (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (he : 0 < e) (hs : s ∈ Icc a b) (hh : h ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : pathBound D e s b p A)
    (hb : ∀ q : ℕ, p = q+1 → pathBound D e s b q B) :
    pathBound D e s b (p+1) (3^H * (Real.exp 1 * T.w D e * A + T.Bstar D e * B)) := by
  intro t hst f hf
  have hw := ht.w_pos hk hd (hs.1.trans hs.2) he
  have hb' := ht.B_nonneg hk hd (hs.1.trans hs.2) he
  have nn : 0 ≤ Real.exp 1 * T.w D e * A + T.Bstar D e * B := by positivity
  have init : cost D.gap e s (p+1) f s = 0 := by rw [cost,intervalIntegral.integral_same]
  apply le_trans _ (le_of_eq (show cost D.gap e s (p+1) f s +
      3^H * (Real.exp 1 * T.w D e * A + T.Bstar D e * B) = _ by rw [init,zero_add]))
  apply cover_increment (lo := T.lo) (hi := T.hi) nn _
    (fun x hx => ht.2.2 x ⟨hs.1.trans hx.1,hx.2⟩) hh hst
  intro i u hu v hv hlo hhi
  apply (cost_increment hd.cGap D.gap_nonneg he hs hu hv p f).trans
  apply add_le_add le_rfl
  obtain ⟨hf',hne⟩ := (Blocks.changes_iff f).mp hf
  by_cases hj : f (Fin.last (p+1)) = T.lead i
  · rw [hj] at hne
    exact ht.return_to_lead hk hd he hs hu hv i hlo hhi _ _ hf' hne.symm hA hB ha hb
  · exact (ht.off_lead hk hd he hs hu hv i hlo hhi _ hj _ hf' hA ha).trans
      (le_add_of_nonneg_right (mul_nonneg hb' hB))

end Leaders.Valid
end ReturnLaws
