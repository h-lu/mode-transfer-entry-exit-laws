module

public import Statement
public import Proofs.Free

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Continuity and linearity on the ordered simplex

The test is evaluated on a whole path before integration. Keeping its
parameters free lets us use the same recursion for the operator and its norm. -/

variable {n k : ℕ} {a b s t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem param_integral {X : Type} [TopologicalSpace X] {S : Set X}
    {T : X → ℝ} (hs : s ∈ Icc a b) (cT : ContinuousOn T S) (hT : MapsTo T S (Icc a b))
    {f : X → ℝ → E} (hf : ContinuousOn f.uncurry (S ×ˢ Icc a b)) :
    ContinuousOn (fun z => ∫ x in s..T z, f z x) S := by
  let u := fun x => (projIcc a b (hs.1.trans hs.2) x : ℝ)
  have cu : Continuous u := continuous_subtype_val.comp continuous_projIcc
  let G := fun z : S => fun x : ℝ => f z (u x)
  have cG : Continuous G.uncurry :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (cu.comp continuous_snd)) (fun p => ⟨p.1.property,(projIcc a b (hs.1.trans hs.2) p.2).property⟩)
  rw [continuousOn_iff_continuous_domRestrict] at cT ⊢
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := s) (μ := volume) cG cT
  apply h.congr
  intro z
  apply intervalIntegral.integral_congr
  intro x hx
  change f z (u x) = f z x
  unfold u
  rw [projIcc_of_mem _ (uIcc_subset_Icc hs (hT z.property) hx)]

omit [NormedSpace ℝ E] in
theorem cII {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : IntervalIntegrable g volume s t :=
  (hg.mono (uIcc_subset_Icc hs ht)).intervalIntegrable

set_option synthInstance.maxHeartbeats 160000

def leftOp (A : Op n) : Op n →L[ℝ] Op n :=
  ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) A

@[simp] theorem leftOp_apply (A B : Op n) : leftOp A B = A * B := rfl

theorem op_integral_mul (A : Op n) {f : ℝ → Op n} (hf : IntervalIntegrable f volume s t) :
    A * (∫ x in s..t, f x) = ∫ x in s..t, A * f x :=
  ((leftOp A).intervalIntegral_comp_comm hf).symm

namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {D : Blocks n k} {M L e : ℝ}

theorem Bounded.cU_pair (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    {X : Type} [TopologicalSpace X] {S : Set X} {T R : X → ℝ}
    (ct : ContinuousOn T S) (ht : MapsTo T S (Icc a b))
    (cr : ContinuousOn R S) (hr : MapsTo R S (Icc a b)) :
    ContinuousOn (fun z => D.U e i (T z) (R z)) S := by
  rcases S.eq_empty_or_nonempty with hS|⟨z,hz⟩
  · simp [hS]
  have cx := ht hz
  exact (((h.cU e i cx).comp ct ht).mul ((h.cU_rev e i cx).comp cr hr)).congr
    (fun _ hu => (h.chain_U e i (ht hu) cx (hr hu)).symm)

theorem Bounded.cOrdered_param (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (p : ℕ) (f : Fin (p+1) → Fin k)
    {X : Type} [TopologicalSpace X] {S : Set X} {T : X → ℝ}
    (ct : ContinuousOn T S) (ht : MapsTo T S (Icc a b))
    {test : X → Op n → E} (c : ContinuousOn test.uncurry (S ×ˢ univ)) :
    ContinuousOn (fun z => D.ordered e s p f (T z) (test z)) S := by
  induction p generalizing X with
  | zero =>
    simp only [ordered]
    exact c.comp (continuousOn_id.prodMk ((h.cU e _ hs).comp ct ht))
      (fun _ hz => ⟨hz,mem_univ _⟩)
  | succ p ih =>
    simp only [ordered]
    apply param_integral hs ct ht
    let i := f (Fin.last (p+1))
    apply ih (fun i => f i.castSucc) (S := S ×ˢ Icc a b) (T := Prod.snd)
      (test := fun z Y => test z.1 (D.U e i (T z.1) z.2 * D.B z.2 * Y))
      continuous_snd.continuousOn (fun _ hz => hz.2)
    let Z := (S ×ˢ Icc a b) ×ˢ (univ : Set (Op n))
    have cz : ContinuousOn (fun z => z.1.1) Z :=
      (continuous_fst.comp continuous_fst).continuousOn
    have cx : ContinuousOn (fun z => z.1.2) Z :=
      (continuous_snd.comp continuous_fst).continuousOn
    have hz : MapsTo (fun z => z.1.1) Z S := fun _ h => h.1.1
    have hx : MapsTo (fun z => z.1.2) Z (Icc a b) := fun _ h => h.1.2
    have cu := h.cU_pair e i (ct.comp cz hz) (ht.comp hz) cx hx
    exact c.comp (cz.prodMk ((cu.mul (h.cB.comp cx hx)).mul continuous_snd.continuousOn))
      (fun _ h => ⟨h.1.1,mem_univ _⟩)


namespace Bounded

theorem cOrdered (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (p : ℕ) (f : Fin (p+1) → Fin k) {test : Op n → E} (c : Continuous test) :
    ContinuousOn (fun t => D.ordered e s p f t test) (Icc a b) :=
  h.cOrdered_param e hs p f (test := fun _ => test) continuousOn_id (mapsTo_id _)
    (c.comp continuous_snd).continuousOn

theorem cOrdered_inside (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) (f : Fin (p+1) → Fin k) (i : Fin k)
    {test : Op n → E} (c : Continuous test) :
    ContinuousOn (fun x => D.ordered e s p f x
      (fun Y => test (D.U e i t x * D.B x * Y))) (Icc a b) := by
  apply h.cOrdered_param e hs p f continuousOn_id (mapsTo_id _)
    (test := fun x Y => test (D.U e i t x * D.B x * Y))
  exact c.comp_continuousOn ((((h.cU_rev e i ht).mul h.cB).comp
    (continuous_fst.continuousOn (s := Icc a b ×ˢ (univ : Set (Op n)))) (fun _ hx => hx.1)).mul continuous_snd.continuousOn)

theorem map_ordered [CompleteSpace E] [CompleteSpace F]
    (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (p : ℕ) (f : Fin (p+1) → Fin k) {test : Op n → E} (c : Continuous test)
    (T : E →L[ℝ] F) :
    D.ordered e s p f t (fun Y => T (test Y)) = T (D.ordered e s p f t test) := by
  induction p generalizing test t with
  | zero => rfl
  | succ p ih =>
    simp only [ordered]
    rw [← T.intervalIntegral_comp_comm
      (cII (h.cOrdered_inside e hs ht p _ _ c) hs ht)]
    apply intervalIntegral.integral_congr
    intro x hx
    exact ih (uIcc_subset_Icc hs ht hx) _ (c.comp (continuous_const.mul continuous_id))

theorem ordered_succ (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) (f : Fin (p+2) → Fin k) :
    D.ordered e s (p+1) f t id = ∫ x in s..t,
      D.U e (f (Fin.last (p+1))) t x * D.B x *
        D.ordered e s p (fun i => f i.castSucc) x id := by
  rw [ordered]
  apply intervalIntegral.integral_congr
  intro x hx
  exact h.map_ordered e hs (uIcc_subset_Icc hs ht hx) p _ continuous_id
    (leftOp (D.U e _ t x * D.B x))

theorem pr_ordered (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) (f : Fin (p+1) → Fin k) :
    D.pr (f (Fin.last p)) * D.ordered e s p f t id = D.ordered e s p f t id := by
  cases p with
  | zero => exact h.pr_U e _ ht hs
  | succ p =>
    rw [h.ordered_succ e hs ht,op_integral_mul]
    case hf => exact cII (((h.cU_rev e _ ht).mul h.cB).mul
      (h.cOrdered e hs p (fun i => f i.castSucc) continuous_id)) hs ht
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← mul_assoc,← mul_assoc,h.pr_U e _ ht (uIcc_subset_Icc hs ht hx)]


theorem ordered_norm_le (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (p : ℕ) (f : Fin (p+1) → Fin k)
    {test : Op n → E} (c : Continuous test) :
    ‖D.ordered e s p f t test‖ ≤ D.ordered e s p f t (fun Y => ‖test Y‖) := by
  induction p generalizing test t with
  | zero => exact le_rfl
  | succ p ih =>
    rw [ordered,ordered]
    apply intervalIntegral.norm_integral_le_of_norm_le hst
    · apply Eventually.of_forall
      intro x hx
      exact ih ⟨hs.1.trans hx.1.le,hx.2.trans ht.2⟩ hx.1.le _
        (c.comp (continuous_const.mul continuous_id))
    · exact cII (h.cOrdered_inside e hs ht p _ _ c.norm) hs ht

theorem norm_M (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (p : ℕ) :
    ‖D.M e p t s‖ ≤ D.mass e p t s := by
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro f _
  split
  · exact h.ordered_norm_le e hs ht hst p f continuous_id
  · simp

theorem mass_nonneg (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (p : ℕ) :
    0 ≤ D.mass e p t s :=
  (norm_nonneg _).trans (h.norm_M e hs ht hst p)

theorem cM (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) (p : ℕ) :
    ContinuousOn (fun t => D.M e p t s) (Icc a b) := by
  apply continuousOn_finsetSum
  intro f _
  by_cases hf : ∀ i : Fin p, f i.castSucc ≠ f i.succ
  · simp only [ite_eq_left hf]
    exact h.cOrdered e hs p f continuous_id
  · simp [hf]
    exact continuousOn_const

end Bounded
end Blocks
end ReturnLaws
