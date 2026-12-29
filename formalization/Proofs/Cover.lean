module

public import Statement
public import Proofs.OneChange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Adding local increments over finitely many closed intervals

An exponential constant in the fixed number of pieces is harmless here.
Removing a piece meeting the midpoint leaves two shorter covering problems.
No ordering of the indices or assumptions about shared endpoints are needed. -/

variable {h : ℕ} {a b s t A : ℝ} {F : ℝ → ℝ} {lo hi : Fin h → ℝ}

theorem covered_increment (hA : 0 ≤ A)
    (step : ∀ i : Fin h, ∀ x ∈ Icc a b, ∀ y ∈ Icc x b, lo i ≤ x → y ≤ hi i →
      F y ≤ F x + A)
    (S : Finset (Fin h)) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (cov : ∀ x ∈ Ioo s t, ∃ i ∈ S, x ∈ Icc (lo i) (hi i)) :
    F t ≤ F s + 3^S.card*A := by
  induction S using Finset.strongInductionOn generalizing s t with
  | _ S ih =>
    rcases ht.1.eq_or_lt with rfl|hlt
    · exact le_add_of_nonneg_right (by positivity)
    obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hlt
    obtain ⟨i,hiS,hm'⟩ := cov m hm
    let u := max s (lo i)
    let v := min t (hi i)
    have su : s ≤ u := le_max_left _ _
    have vt : v ≤ t := min_le_left _ _
    have uv : u ≤ v := (max_le hm.1.le hm'.1).trans (le_min hm.2.le hm'.2)
    have xu := su.trans (uv.trans (vt.trans ht.2))
    have left : F u ≤ F s + 3^(S.erase i).card * A := by
      apply ih _ (Finset.erase_ssubset hiS) hs ⟨su,uv.trans (vt.trans ht.2)⟩
      intro x hx
      obtain ⟨j,hj,hx'⟩ := cov x ⟨hx.1,hx.2.trans_le (uv.trans vt)⟩
      refine ⟨j,Finset.mem_erase.mpr ⟨?_,hj⟩,hx'⟩
      intro he
      subst j
      exact hx.2.not_ge (max_le hx.1.le hx'.1)
    have right : F t ≤ F v + 3^(S.erase i).card * A := by
      apply ih _ (Finset.erase_ssubset hiS)
        ⟨hs.1.trans (su.trans uv),vt.trans ht.2⟩ ⟨vt,ht.2⟩
      intro x hx
      obtain ⟨j,hj,hx'⟩ := cov x ⟨(su.trans uv).trans_lt hx.1,hx.2⟩
      refine ⟨j,Finset.mem_erase.mpr ⟨?_,hj⟩,hx'⟩
      intro he
      subst j
      exact hx.1.not_ge (le_min hx.2.le hx'.2)
    have middle := step i u ⟨hs.1.trans su,uv.trans (vt.trans ht.2)⟩
      v ⟨uv,vt.trans ht.2⟩ (le_max_right _ _) (min_le_right _ _)
    have hc : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hiS).symm
    have aux : A ≤ 3^(S.erase i).card * A :=
      le_mul_of_one_le_left hA (one_le_pow₀ (by norm_num))
    rw [hc,pow_succ]
    linarith

theorem cover_increment (hA : 0 ≤ A)
    (step : ∀ i : Fin h, ∀ x ∈ Icc a b, ∀ y ∈ Icc x b, lo i ≤ x → y ≤ hi i →
      F y ≤ F x + A)
    (cov : ∀ x ∈ Icc a b, ∃ i, x ∈ Icc (lo i) (hi i)) {H : ℕ} (hh : h ≤ H)
    (ht : t ∈ Icc a b) : F t ≤ F a + 3^H*A := by
  have h := covered_increment hA step Finset.univ (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
    (fun x hx => by
      obtain ⟨i,hi⟩ := cov x ⟨hx.1.le,hx.2.le.trans ht.2⟩
      exact ⟨i,Finset.mem_univ _,hi⟩)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (by gcongr; norm_num)

end ReturnLaws
