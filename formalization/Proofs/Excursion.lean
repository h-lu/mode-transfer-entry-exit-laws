module

public import Statement
public import Proofs.Amplitude

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Coordinates of the two-block example in the common statement -/

set_option synthInstance.maxHeartbeats 160000
variable {n : ℕ}

def observe (i : Fin n) (v : Vec n) : Op n →L[ℝ] ℝ :=
  (coordinate i).comp (ContinuousLinearMap.apply ℝ (Vec n) v)

@[simp] theorem observe_apply (i : Fin n) (v : Vec n) (X : Op n) :
    observe i v X = X v i := rfl

theorem apply_axis_le (i j : Fin n) (X : Op n) : X (axis j) i ≤ ‖X‖ := by
  apply le_trans (le_abs_self _)
  exact (coord_le _ _).trans (by simpa using X.le_opNorm (axis j))

namespace Excursion
variable {g : ℝ → ℝ} {a b e s t x M : ℝ}

theorem bounded (cg : ContinuousOn g (Icc a b)) (hM : 0 < M)
    (hg : ∀ x ∈ Icc a b, |g x| ≤ M) (hb : ‖(excursion g).B 0‖ ≤ M) :
    (excursion g).Bounded a b M M := by
  refine ⟨by decide,Function.surjective_id,continuousOn_const,continuousOn_const,?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · simp only [excursion,ite_eq_left hi,abs_zero]
      exact ⟨continuousOn_const,fun _ _ => hM.le⟩
    · simp only [excursion,ite_eq_right hi,abs_neg]
      exact ⟨cg.neg,hg⟩
  intro x _
  refine ⟨by simpa only [excursion,norm_zero] using hM.le,hb,?_⟩
  intro i j
  simp [excursion]

theorem exists_bound (cg : ContinuousOn g (Icc a b)) :
    ∃ M > 0, (excursion g).Bounded a b M M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  refine ⟨max (max 1 K) ‖(excursion g).B 0‖,
    one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  exact bounded cg (one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x hx => (hK x hx).trans ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _)

theorem B_apply (g : ℝ → ℝ) (x : ℝ) (v : Vec 2) (j : Fin 2) :
    (excursion g).B x v j = v (other j) := by
  rw [mat_apply,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two]
  fin_cases j <;> norm_num [excursion] <;> rfl

theorem off (g : ℝ → ℝ) : (excursion g).OffDiag := by
  intro x
  refine ⟨rfl, fun i => ?_⟩
  ext v j
  have hn : other j ≠ j := by fin_cases j <;> decide
  by_cases hi : j = i
  · subst i
    simp only [mul_apply_eq_comp,Blocks.pr_apply,B_apply]
    simp [excursion,hn]
  · simp [excursion,hi]

theorem gap_eq (hx : 0 ≤ g x) (i : Fin 2) :
    (excursion g).gap i x = if i = 0 then 0 else g x := by
  have eq : (excursion g).topRate x = 0 := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨j,rfl⟩
      simp only [excursion]
      split <;> simp [hx]
    · exact (excursion g).le_top 0 x
  unfold Blocks.gap
  rw [eq]
  split <;> simp_all [excursion]

theorem gap_sum (hg : ∀ x ∈ Icc a b, 0 ≤ g x) {i j : Fin 2} (hij : i ≠ j) :
    EqOn ((excursion g).gap i + (excursion g).gap j) g (Icc a b) := by
  intro x hx
  rw [Pi.add_apply,gap_eq (hg x hx),gap_eq (hg x hx)]
  fin_cases i <;> fin_cases j <;> simp_all

theorem weight_eq (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i : Fin 2) :
    discount ((excursion g).gap i) e t s = weight g e i t s := by
  have eq : (∫ x in s..t, (excursion g).gap i x) =
      ∫ x in s..t, if i = 0 then 0 else g x :=
    intervalIntegral.integral_congr (fun x hx => gap_eq (hg x (uIcc_subset_Icc hs ht hx)) i)
  unfold weight discount
  rw [eq]
  split <;> simp_all


theorem free_apply (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i : Fin 2) (v : Vec 2) :
    (excursion g).free e t s v i = weight g e i t s * v i := by
  rw [Blocks.free,Fin.sum_univ_two,(off g).discount,(off g).discount,
    weight_eq hg e hs ht,weight_eq hg e hs ht]
  fin_cases i <;> simp [excursion]

theorem coefficient (h : (excursion g).Bounded a b M M)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (e : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (p : ℕ) (j : Fin 2) (v : Vec 2) :
    (excursion g).M e p t s v j = amp g e s p j t * v (origin p j) := by
  let D := excursion g
  induction p generalizing j t with
  | zero =>
    rw [Blocks.M_zero,free_apply hg e hs ht]
    rfl
  | succ p ih =>
    let F := fun x => D.free e t x * D.coupling x * D.M e p x s
    have ci : IntervalIntegrable F volume s t :=
      cII (((h.cFree_rev e ht).mul h.cCoupling).mul (h.cM e hs p)) hs ht
    rw [h.M_succ e hs ht,amp,origin,← intervalIntegral.integral_mul_const]
    change observe j v (∫ x in s..t, F x) = _
    rw [← (observe j v).intervalIntegral_comp_comm ci]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := uIcc_subset_Icc hs ht hx
    change D.free e t x (D.coupling x (D.M e p x s v)) j = _
    unfold D
    rw [free_apply hg e hx' ht,(off g).coupling,B_apply,ih hx',← mul_assoc]

theorem le_coefficient (cg : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (e : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (p : ℕ) (j : Fin 2) :
    amp g e s p j t ≤ ‖(excursion g).M e p t s‖ := by
  obtain ⟨_,_,h⟩ := exists_bound cg
  have he := apply_axis_le j (origin p j) ((excursion g).M e p t s)
  rw [coefficient h hg e hs ht] at he
  simpa [axis] using he


theorem le_tail (cg : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (p : ℕ) (j : Fin 2) :
    amp g e s (p+1) j t ≤ ‖(excursion g).tail e p t s‖ := by
  obtain ⟨_,_,h⟩ := exists_bound cg
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  let i := origin (p+1) j
  have sum := (observe j (axis i)).hasSum (Blocks.tail_hasSum (h.hasSum_M he.ne' hs ht') p)
  have pos (m : ℕ) : 0 ≤ (excursion g).M e m t s (axis i) j := by
    rw [coefficient h hg e hs ht']
    apply mul_nonneg (amp_nonneg g e ht.1 m j)
    change 0 ≤ coordinate _ (axis i)
    rw [coord_axis]
    split <;> norm_num
  have hl := le_hasSum sum 0 (fun _ _ => pos _)
  apply le_trans _ (apply_axis_le j i _)
  apply le_trans _ hl
  rw [observe_apply,zero_add,coefficient h hg e hs ht']
  simp [i,axis]

end Excursion
end ReturnLaws
