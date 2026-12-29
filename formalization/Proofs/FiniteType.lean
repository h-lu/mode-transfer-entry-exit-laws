module

public import Statement
public import Proofs.Power

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## From the finite-type hypothesis to simultaneous gap estimates -/

variable {n k r m : ℕ} {f g : ℝ → ℝ} {a b c M s t : ℝ}

namespace CBound

theorem diff (hf : CBound r a b M f) (hg : CBound r a b M g) (hab : a < b) :
    CBound r a b (2*M) (f-g) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro j hj x hx
  have hle : (j : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hj
  rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hab)
    ((hf.1.of_le hle) x hx) ((hg.1.of_le hle) x hx)]
  exact (norm_sub_le _ _).trans (by linarith [hf.2 j hj x hx,hg.2 j hj x hx])

theorem cont (hf : CBound r a b M f) (hab : a < b) {j : ℕ} (hj : j ≤ r) :
    ContinuousOn (iteratedDerivWithin j f (Icc a b)) (Icc a b) :=
  hf.1.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)

theorem deriv (hf : CBound r a b M f) (hab : a < b) {j : ℕ} (hj : j < r)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) x) x := by
  rw [iteratedDerivWithin_succ]
  have d := hf.1.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
    (uniqueDiffOn_Icc hab)
  exact (d x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem difference_le (hf : CBound r a b M f) (hab : a < b) {j : ℕ} (hj : j < r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    |iteratedDerivWithin j f (Icc a b) t - iteratedDerivWithin j f (Icc a b) s| ≤ M*(t-s) := by
  rcases ht.1.eq_or_lt with rfl | hst
  · simp
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ _ hst
    ((hf.cont hab hj.le).mono (Icc_subset_Icc hs.1 ht.2))
    (fun x hx => hf.deriv hab hj (Ioo_subset_Ioo hs.1 ht.2 hx))
  rw [eq_div_iff (sub_pos.mpr hst).ne'] at hx'
  rw [← hx',abs_mul,abs_of_pos (sub_pos.mpr hst)]
  exact mul_le_mul_of_nonneg_right (hf.2 _ hj x
    (Icc_subset_Icc hs.1 ht.2 (Ioo_subset_Icc_self hx))) (sub_nonneg.mpr hst.le)

end CBound


namespace FiniteOrder

def radius (M c : ℝ) := min 1 (c / (4*M))

theorem radius_pos (hM : 0 < M) (hc : 0 < c) : 0 < radius M c :=
  lt_min one_pos (by positivity)

variable {D : Blocks n k}

theorem one_gap (hab : a < b) (hM : 0 < M) (hc : 0 < c)
    (hd : D.FiniteType r a b M c) {i j : Fin k} (hij : i ≠ j)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (hshort : t-s ≤ radius M c) :
    Subdivide (Power (D.rate i - D.rate j) r (dropC (c/2) r)) (2^r) s t := by
  let f := D.rate i - D.rate j
  let F := fun m => iteratedDerivWithin m f (Icc a b)
  have cb : CBound (r+1) a b (2*M) f := (hd.1 i).diff (hd.1 j) hab
  have hs' : s ∈ Icc a b := ⟨hs,hst.le.trans ht⟩
  obtain ⟨m,hm,h0⟩ := hd.2 i j hij s hs'
  have hf (x : ℝ) (hx : x ∈ Icc s t) : c/2 ≤ |F m x| := by
    have h1 : |F m x - F m s| ≤ 2*M*(x-s) :=
      cb.difference_le hab (by omega) hs' ⟨hx.1,hx.2.trans ht⟩
    have h2 := (le_div_iff₀ (by positivity : 0 < 4*M)).mp (le_min_iff.mp hshort).2
    have h3 : c ≤ |F m s| := h0
    have h4 := abs_sub_abs_le_abs_sub (F m s) (F m x)
    rw [abs_sub_comm (F m s) (F m x)] at h4
    nlinarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left hx.2 hM.le]
  have eq : F 0 = D.rate i - D.rate j := iteratedDerivWithin_zero
  rw [← eq]
  exact uniform_power hst (by positivity) (le_min_iff.mp hshort).1 hm
    (fun l hl => (cb.cont hab (by omega)).mono (Icc_subset_Icc hs ht))
    (fun l hl x hx => cb.deriv hab (by omega) (Ioo_subset_Ioo hs ht hx)) hf

def powers (D : Blocks n k) (r : ℕ) (c : ℝ) (S : Finset (Fin k × Fin k)) (a b : ℝ) :=
  ∀ i j, (i,j) ∈ S → i ≠ j → Power (D.rate i - D.rate j) r c a b

theorem all_gaps (hab : a < b) (hM : 0 < M) (hc : 0 < c)
    (hd : D.FiniteType r a b M c) (hs : a ≤ s) (hst : s < t)
    (ht : t ≤ b) (hshort : t-s ≤ radius M c) (S : Finset (Fin k × Fin k)) :
    Subdivide (powers D r (dropC (c/2) r) S) ((2^r)^S.card) s t := by
  have cp := dropC_pos (by positivity : 0 < c/2) r
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    exact sub_one hst (by simp [powers])
  | @insert z S hz ih =>
    rw [Finset.card_insert_of_notMem hz,pow_succ]
    apply ih.refine
    intro u v hu huv hv ps
    have hstep : Subdivide (fun l r' => z.1 ≠ z.2 →
        Power (D.rate z.1 - D.rate z.2) r (dropC (c/2) r) l r') (2^r) u v := by
      by_cases h : z.1 = z.2
      · exact (sub_one huv (fun he => (he h).elim)).weaken (Nat.one_le_pow _ _ (by decide))
      exact (one_gap hab hM hc hd h (hs.trans hu) huv (hv.trans ht)
        ((sub_le_sub hv hu).trans hshort)).mono (fun _ _ _ _ _ h _ => h)
    apply hstep.mono
    intro x y hx _ hy pz i j hij hi
    rcases Finset.mem_insert.mp hij with h|h
    · subst z
      exact pz hi
    exact (ps _ _ h hi).sub cp.le hx hy


/-- One exceptional label on an interval. Every other block pays the
displayed power loss. -/
def separated (D : Blocks n k) (r : ℕ) (c a b : ℝ) :=
  ∃ i, ∀ j, j ≠ i → ∀ x ∈ Icc a b, c * depth a b x ^ r ≤ D.gap j x

theorem positive_span (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Ioo a b, f x ≠ 0)
    {y : ℝ} (hy : y ∈ Ioo a b) (h0 : 0 ≤ f y) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ f x := by
  have hp := h0.lt_of_ne (hn _ hy).symm
  by_contra! h
  have hxy : (0 : ℝ) ∈ Ioo (f x) (f y) := ⟨h,hp⟩
  rcases le_total x y with hl|hr
  · obtain ⟨z,hz,eq⟩ := intermediate_value_Ioo hl
      (hf.mono (Icc_subset_Icc hx.1 hy.2.le)) hxy
    exact hn z (Ioo_subset_Ioo hx.1 hy.2.le hz) eq
  · obtain ⟨z,hz,eq⟩ := intermediate_value_Ioo' hr
      (hf.mono (Icc_subset_Icc hy.1.le hx.2)) hxy
    exact hn z (Ioo_subset_Ioo hy.1.le hx.2 hz) eq

theorem apart (hd : D.Bounded a b M M) (hc : 0 < c)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
    (hp : powers D r c Finset.univ s t) : separated D r c s t := by
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr hst
  have ne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd.1)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => D.rate i y) ne
  refine ⟨i,fun j hj x hx => ?_⟩
  have h := hp i j (Finset.mem_univ _) hj.symm
  have cf := ((hd.rates i).sub (hd.rates j)).mono (Icc_subset_Icc hs ht)
  have hz := positive_span cf (fun _ hh => h.no_zero hc hh) hy
    (sub_nonneg.mpr (hi j (Finset.mem_univ _))) hx
  apply (h x hx).trans
  rw [abs_of_nonneg hz]
  exact sub_le_sub_right (D.le_top i x) (D.rate j x)


def model (r : ℕ) (c s t : ℝ) (right : Bool) (x : ℝ) :=
  c * (if right then t-x else x-s)^r

def directed (D : Blocks n k) (r : ℕ) (c a b : ℝ) :=
  ∃ i, ∃ right, ∀ j, j ≠ i → ∀ x ∈ Icc a b, model r c a b right x ≤ D.gap j x

theorem direct (hab : a < b) (hp : separated D r c a b) :
    Subdivide (directed D r c) 2 a b := by
  obtain ⟨i,hi⟩ := hp
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := ⟨by unfold x; linarith,by unfold x; linarith⟩
  have left : directed D r c a x := by
    refine ⟨i,false,fun j hj y hy => ?_⟩
    have h := hi j hj y ⟨hy.1,hy.2.trans hx.2.le⟩
    have he : y-a ≤ b-y := by unfold x at hy; linarith [hy.2]
    rw [depth,min_eq_left he] at h
    exact h
  have right : directed D r c x b := by
    refine ⟨i,true,fun j hj y hy => ?_⟩
    have h := hi j hj y ⟨hx.1.le.trans hy.1,hy.2⟩
    have he : b-y ≤ y-a := by unfold x at hy; linarith [hy.1]
    rw [depth,min_eq_right he] at h
    exact h
  exact (sub_one hx.1 left).append (sub_one hx.2 right) (Ioo_subset_Icc_self hx)

theorem subdivision (hab : a < b) (hM : 0 < M) (hc : 0 < c)
    (n k r : ℕ) :
    ∃ N : ℕ, ∀ D : Blocks n k, D.Bounded a b M M → D.FiniteType r a b M c →
      OnPairs a b fun s t => Subdivide (directed D r (dropC (c/2) r)) N s t := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/radius M c)
  have hn := (div_lt_iff₀ (radius_pos hM hc)).mp hN
  let S := (Finset.univ : Finset (Fin k × Fin k))
  refine ⟨N * (((2^r)^S.card)*2),fun D hd hf s hs t ht => ?_⟩
  apply (short ht.1 (radius_pos hM hc) ((sub_le_sub ht.2 hs.1).trans hn.le)).refine
  intro x y hx hxy hy hlen
  have hp := all_gaps hab hM hc hf (hs.1.trans hx) hxy (hy.trans ht.2) hlen S
  apply hp.refine
  intro u v hu huv hv h
  exact direct huv (apart hd (dropC_pos (by positivity) _)
    (hs.1.trans (hx.trans hu)) huv (hv.trans (hy.trans ht.2)) h)

end FiniteOrder
end ReturnLaws
