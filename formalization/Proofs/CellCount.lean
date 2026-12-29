module

public import Statement
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Rolle's theorem with multiplicities on a closed interval -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}

/-- Each gap contributes a distinct derivative zero outside the given list. -/
theorem gap_count {F G : Finset ℝ} (hf : ContinuousOn f (Icc a b))
    (hF : ∀ t ∈ F, t ∈ Icc a b ∧ f t = 0)
    (hG : ∀ t ∈ Icc a b, deriv f t = 0 → t ∈ G) :
    F.card ≤ (G \ F).card + 1 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨m,hm,hm'⟩ := F.exists_max_image id hne
  have h (x : ℝ) (hx : x ∈ F.erase m) :
      ∃ t ∈ G \ F, x < t ∧ ∀ y ∈ F, x < y → t < y := by
    obtain ⟨hx',hx⟩ := Finset.mem_erase.mp hx
    have hm'' : x < m := lt_of_le_of_ne (hm' _ hx) hx'
    obtain ⟨y,hy,hy'⟩ := (F.filter (x < ·)).exists_min_image id
      ⟨m,Finset.mem_filter.mpr ⟨hm,hm''⟩⟩
    obtain ⟨hy,hxy⟩ := Finset.mem_filter.mp hy
    have hs := Icc_subset_Icc (hF _ hx).1.1 (hF _ hy).1.2
    obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero hxy (hf.mono hs)
      ((hF _ hx).2.trans (hF _ hy).2.symm)
    have hh (z) (hz : z ∈ F) (hxz : x < z) : t < z :=
      ht.2.trans_le (hy' _ (Finset.mem_filter.mpr ⟨hz,hxz⟩))
    exact ⟨t,Finset.mem_sdiff.mpr ⟨hG _ (hs (Ioo_subset_Icc_self ht)) hd,
      fun hin => lt_irrefl _ (hh _ hin ht.1)⟩,ht.1,hh⟩
  choose! c hc hh h' using h
  have hle : (F.erase m).card ≤ (G \ F).card := by
    apply Finset.card_le_card_of_injOn c (fun x hx => hc _ hx)
    intro x hx y hy he
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact False.elim ((h' x hx y (Finset.mem_erase.mp hy).2 hxy).not_ge
        ((hh y hy).le.trans_eq he.symm))
    · exact hxy
    · exact False.elim ((h' y hy x (Finset.mem_erase.mp hx).2 hxy).not_ge
        ((hh x hx).le.trans_eq he))
  rw [Finset.card_erase_of_mem hm] at hle
  omega


theorem count (hf : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ n f t)
    (hn : ∀ t ∈ Icc (-T) T, iteratedDeriv n f t ≠ 0) : Count n T f := by
  classical
  induction n generalizing f with
  | zero =>
    refine ⟨∅,fun _ => 0,?_,by simp,by simp⟩
    intro t
    simp only [Finset.notMem_empty,false_iff,not_and]
    exact fun ht => by simpa using hn _ ht
  | succ n ih =>
    obtain ⟨G,m,hG,hm,hcard⟩ := ih (f := deriv f)
      (fun t ht => cd_deriv (hf t ht) (by simp))
      (fun t ht => by simpa only [iteratedDeriv_succ'] using hn t ht)
    have hc : ContinuousOn f (Icc (-T) T) := fun _ hx => (hf _ hx).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Icc (-T) T, deriv f t = 0 → t ∈ G :=
      fun t ht he => (hG t).mpr ⟨ht,he⟩
    have hfin : {t ∈ Icc (-T) T | f t = 0}.Finite := by
      by_contra h
      obtain ⟨F,hF,hk⟩ := Set.Infinite.exists_subset_card_eq h (G.card+2)
      have h' := gap_count (F := F) hc (fun t ht => hF ht) hd
      have hh : (G \ F).card ≤ G.card := Finset.card_le_card Finset.sdiff_subset
      omega
    obtain ⟨F,hF⟩ := hfin.exists_finset_coe
    have hh (x) : x ∈ F ↔ x ∈ Icc (-T) T ∧ f x = 0 := by
      change x ∈ (↑F : Set ℝ) ↔ _
      rw [hF]; rfl
    refine ⟨F,fun x => (if x ∈ G then m x else 0)+1,hh,?_,?_⟩
    · intro t ht
      obtain ⟨ht,he⟩ := (hh _).mp ht
      dsimp only
      split_ifs with hy
      · obtain ⟨_,hm₀,hm₁⟩ := hm _ hy
        refine ⟨Nat.succ_pos _,?_,by rw [iteratedDeriv_succ']; exact hm₁⟩
        rintro (_|i) hi
        · simpa using he
        · rw [iteratedDeriv_succ']
          exact hm₀ i (Nat.lt_of_succ_lt_succ hi)
      · refine ⟨Nat.succ_pos _,fun i hi => ?_,?_⟩
        · have : i = 0 := by omega
          simpa [this] using he
        · simpa using (show deriv f t ≠ 0 from fun h => hy (hd _ ht h))
    · have hle := gap_count (F := F) hc (fun _ h => (hh _).mp h) hd
      have hl : (G \ F).card ≤ ∑ i ∈ G \ F, m i := by
        simpa using Finset.sum_le_sum (s := G \ F) (f := fun _ => (1:ℕ)) (g := m)
          (fun i hi => (hm i (Finset.mem_sdiff.mp hi).1).1)
      rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_comm]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      have he := G.sum_inter_add_sum_sdiff F m
      omega


theorem jet_add (j k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (k+j) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ,ih,Nat.add_succ,iteratedDeriv_succ]

theorem finite_knots (hf : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ n f t)
    (hn : ∀ t ∈ Icc (-T) T, iteratedDeriv n f t ≠ 0) : (knots n T f).Finite := by
  let S (j : ℕ) := {t ∈ Icc (-T) T | iteratedDeriv j f t = 0}
  have h (j) (hj : j ∈ Ico 1 n) : (S j).Finite := by
    have hle := hj.2.le
    have hh : Count (n-j) T (iteratedDeriv j f) := by
      apply count
      · intro t ht
        apply cd_iterated
        simpa only [← Nat.cast_add,Nat.sub_add_cancel hle] using hf t ht
      · intro t ht
        rw [jet_add,Nat.add_sub_of_le hle]
        exact hn t ht
    obtain ⟨F,_,hh,_⟩ := hh
    exact F.finite_toSet.subset fun _ ht => (hh _).mpr ht
  apply ((Set.finite_singleton (-T)).union ((Set.finite_singleton T).union
    ((finite_Ico 1 n).biUnion h))).subset
  rintro t ⟨ht,h₁|h₂|⟨j,hj,hj'⟩⟩
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · exact .inr (.inr (mem_iUnion₂.mpr ⟨j,hj,ht,hj'⟩))


theorem initial (hn : 2 ≤ n) (hf : ContinuousOn f (Icc (-T) T))
    (hk : (knots n T f).Finite) (ht : t ∈ Ioc (-T) T) (hz : f t = 0)
    (hneg : ∀ s ∈ Ico (-T) t, f s < 0) :
    ∃ l r, Initial n T f l r ∧ t ∈ Icc l r := by
  classical
  have hT := ht.1.le.trans ht.2
  obtain ⟨F,hF⟩ := hk.exists_finset_coe
  have h₁ : -T ∈ F := by
    change -T ∈ (↑F : Set ℝ)
    rw [hF]
    exact ⟨left_mem_Icc.mpr hT,.inl rfl⟩
  have h₂ : T ∈ F := by
    change T ∈ (↑F : Set ℝ)
    rw [hF]
    exact ⟨right_mem_Icc.mpr hT,.inr (.inl rfl)⟩
  obtain ⟨l,hl,hl'⟩ := (F.filter (· < t)).exists_max_image id
    ⟨-T,Finset.mem_filter.mpr ⟨h₁,ht.1⟩⟩
  obtain ⟨r,hr,hr'⟩ := (F.filter (t ≤ ·)).exists_min_image id
    ⟨T,Finset.mem_filter.mpr ⟨h₂,ht.2⟩⟩
  obtain ⟨hl,hlt⟩ := Finset.mem_filter.mp hl
  obtain ⟨hr,htr⟩ := Finset.mem_filter.mp hr
  have hmem (z) : z ∈ F ↔ z ∈ knots n T f := by rw [← hF]; rfl
  have h₃ := (hmem _).mp hl
  have h₄ := (hmem _).mp hr
  have h₅ (u) (hu : u ∈ Ioo l r) : u ∉ knots n T f := by
    rw [← hmem]
    intro hu'
    rcases lt_or_ge u t with hut|hut
    · exact hu.1.not_ge (hl' u (Finset.mem_filter.mpr ⟨hu',hut⟩))
    · exact hu.2.not_ge (hr' u (Finset.mem_filter.mpr ⟨hu',hut⟩))
  have hlr := hlt.trans_le htr
  have hfl := hneg l ⟨h₃.1.1,hlt⟩
  refine ⟨l,r,⟨⟨hlr,h₃,h₄,h₅⟩,mul_nonpos_of_nonpos_of_nonneg hfl.le ?_,?_⟩,hlt.le,htr⟩
  · by_contra! hfr
    have hs := Icc_subset_Icc h₃.1.1 h₄.1.2
    obtain ⟨u,hu,hh⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hlr.le) (hf.mono hs)
    have h₆ : 0 ≤ f u := hz ▸ (show f t ≤ f u from hh (show t ∈ Icc l r from ⟨hlt.le,htr⟩))
    have h₇ : u ∈ Ioo l r :=
      ⟨hu.1.lt_of_ne fun h => (hfl.trans_le h₆).ne (congrArg f h),
        hu.2.lt_of_ne fun h => (hfr.trans_le h₆).ne (congrArg f h.symm)⟩
    apply h₅ u h₇
    exact ⟨hs hu,.inr (.inr ⟨1,⟨le_rfl,hn⟩,by
      simpa using (hh.isLocalMax (Icc_mem_nhds h₇.1 h₇.2)).deriv_eq_zero⟩)⟩
  · intro a b hab hb
    exact mul_pos_of_neg_of_neg (hneg _ ⟨hab.2.1.1.1,hab.1.trans (hb.trans_lt hlt)⟩)
      (hneg _ ⟨hab.2.2.1.1.1,hb.trans_lt hlt⟩)

end Cell
end ReturnLaws
