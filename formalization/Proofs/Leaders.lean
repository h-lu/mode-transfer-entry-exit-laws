module

public import Statement
public import Proofs.Cover

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The minimum gap to a nonleader on a leader piece -/
namespace Leaders
variable {h k n : ℕ} {a b M L e : ℝ} {T : Leaders k h} {D : Blocks n k}

theorem alternatives (T : Leaders k h) (hk : 2 ≤ k) (i : Fin h) :
    (Finset.univ.erase (T.lead i)).Nonempty := by
  obtain ⟨j,l,hjl⟩ := two_labels hk
  by_cases hj : j = T.lead i
  · exact ⟨l,Finset.mem_erase.mpr ⟨by rw [← hj]; exact hjl.symm,Finset.mem_univ _⟩⟩
  exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩

theorem g_eq (T : Leaders k h) (D : Blocks n k) (hk : 2 ≤ k) (i : Fin h) :
    T.g D i = (Finset.univ.erase (T.lead i)).inf' (T.alternatives hk i) D.gap := by
  ext x
  rw [Finset.inf'_apply,Finset.inf'_eq_csInf_image,g]
  congr 1
  ext z
  simp [eq_comm]

theorem g_le (T : Leaders k h) (D : Blocks n k) (hk : 2 ≤ k) {i : Fin h}
    {j : Fin k} (hj : j ≠ T.lead i) (x : ℝ) : T.g D i x ≤ D.gap j x := by
  rw [g_eq T D hk,Finset.inf'_apply]
  exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)

theorem g_nonneg (T : Leaders k h) (D : Blocks n k) (hk : 2 ≤ k) (i : Fin h) (x : ℝ) :
    0 ≤ T.g D i x := by
  rw [g_eq T D hk,Finset.inf'_apply]
  exact Finset.le_inf' _ _ (fun j _ => D.gap_nonneg j x)

theorem cg (T : Leaders k h) (hk : 2 ≤ k) (hd : D.Bounded a b M L) (i : Fin h) :
    ContinuousOn (T.g D i) (Icc a b) := by
  rw [g_eq T D hk]
  exact ContinuousOn.finset_inf' _ (fun j _ => hd.cGap j)

theorem le_w (T : Leaders k h) (D : Blocks n k) (e : ℝ) (i : Fin h) :
    width (T.lo i) (T.hi i) e (T.g D i) ≤ T.w D e :=
  le_csSup (finite_range _).bddAbove (mem_range_self i)

theorem le_B (T : Leaders k h) (D : Blocks n k) (e : ℝ) (i : Fin h) :
    area (T.lo i) (T.hi i) e (T.g D i) ≤ T.Bstar D e :=
  le_csSup (finite_range _).bddAbove (mem_range_self i)

namespace Valid

theorem span (ht : T.Valid D a b) (i : Fin h) : T.lo i < T.hi i :=
  (ht.1 i).2.1

theorem sub (ht : T.Valid D a b) (i : Fin h) : Icc (T.lo i) (T.hi i) ⊆ Icc a b :=
  Icc_subset_Icc (ht.1 i).1 (ht.1 i).2.2.1

theorem cGap (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L) (i : Fin h) :
    ContinuousOn (T.g D i) (Icc (T.lo i) (T.hi i)) :=
  (T.cg hk hd i).mono (ht.sub i)

theorem w_pos (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (hab : a ≤ b) (he : 0 < e) : 0 < T.w D e := by
  obtain ⟨i,_⟩ := ht.2.2 a (left_mem_Icc.mpr hab)
  exact (width_pos (ht.span i) he (ht.cGap hk hd i) (fun _ _ => T.g_nonneg D hk i _)).trans_le
    (T.le_w D e i)

theorem w_area (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (hab : a ≤ b) (he : 0 < e) : T.w D e ^ 2 / (2*Real.exp 1) ≤ T.Bstar D e := by
  obtain ⟨i,_⟩ := ht.2.2 a (left_mem_Icc.mpr hab)
  have ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨i,Finset.mem_univ _⟩
  let W := fun j => width (T.lo j) (T.hi j) e (T.g D j)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' ne W
  have eq : T.w D e = W j := by
    rw [← hj,Finset.sup'_eq_csSup_image,Finset.coe_univ,image_univ]
    rfl
  rw [eq]
  exact (width_area (ht.cGap hk hd j) (fun _ _ => T.g_nonneg D hk j _) he
    (ht.span j).le).trans (T.le_B D e j)

theorem area_w (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (hab : a ≤ b) (he : 0 < e) : T.Bstar D e ≤ ((b-a)*Real.exp 1) * T.w D e := by
  obtain ⟨i,_⟩ := ht.2.2 a (left_mem_Icc.mpr hab)
  have hw := ht.w_pos hk hd hab he
  refine csSup_le ⟨_,mem_range_self i⟩ ?_
  rintro _ ⟨j,rfl⟩
  rw [mul_assoc]
  exact (area_upper (ht.cGap hk hd j) (fun _ _ => T.g_nonneg D hk j _) he
    (ht.span j).le hw (T.le_w D e j)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub (ht.1 j).2.2.1 (ht.1 j).1) (by positivity))

end Valid
end Leaders
end ReturnLaws
