module

public import Statement
public import Proofs.Intervals

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quantitative descent through derivatives on a short interval -/

namespace FiniteOrder
variable {a b c u v x y z : ℝ} {f g : ℝ → ℝ} {m r : ℕ}

theorem same_sign (cf : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Ioo a b, f t ≠ 0)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) :
    0 < f x ∧ 0 < f y ∨ f x < 0 ∧ f y < 0 := by
  have sub := Icc_subset_Ioo hx.1 hy.2
  have c := cf.mono (sub.trans Ioo_subset_Icc_self)
  rcases (hf _ hx).lt_or_gt with hn|hp <;> rcases (hf _ hy).lt_or_gt with hm|hq
  · exact Or.inr ⟨hn,hm⟩
  · obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hxy c (show 0 ∈ Icc (f x) (f y) from ⟨hn.le,hq.le⟩)
    exact (hf t (sub ht) eq).elim
  · obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hxy c (show 0 ∈ Icc (f y) (f x) from ⟨hm.le,hp.le⟩)
    exact (hf t (sub ht) eq).elim
  · exact Or.inl ⟨hp,hq⟩

theorem power_step (hc : 0 < c)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : Power g m c a b) (hf : ∀ t ∈ Ioo a b, f t ≠ 0) :
    Power f (m+1) (c / 2^(m+1)) a b := by
  intro x hx
  let d := depth a b x / 2
  have hd1 : 2*d ≤ x-a := by unfold d depth; linarith [min_le_left (x-a) (b-x)]
  have hd2 : 2*d ≤ b-x := by unfold d depth; linarith [min_le_right (x-a) (b-x)]
  have eq : c / 2^(m+1) * depth a b x ^ (m+1) = c * d^m * d := by
    unfold d
    rw [div_pow,pow_succ,pow_succ]
    ring
  rw [eq]
  rcases (show 0 ≤ d from div_nonneg (depth_nn hx) (by norm_num)).eq_or_lt with h0|hd
  · rw [← h0,mul_zero]; exact abs_nonneg _
  have h1 : x-d ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have h2 : x+d ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have h3 : x-d < x := by linarith
  have h4 : x < x+d := by linarith
  have sf := same_sign cf hf h1 h2 (h3.trans h4).le
  obtain ⟨u,hu,hgu⟩ := exists_hasDerivAt_eq_slope f g h3
    (cf.mono (Icc_subset_Icc h1.1.le hx.2))
    (fun t ht => df t (Ioo_subset_Ioo h1.1.le hx.2 ht))
  obtain ⟨v,hv,hgv⟩ := exists_hasDerivAt_eq_slope f g h4
    (cf.mono (Icc_subset_Icc hx.1 h2.2.le))
    (fun t ht => df t (Ioo_subset_Ioo hx.1 h2.2.le ht))
  rw [show x-(x-d) = d by ring,eq_div_iff hd.ne'] at hgu
  rw [show x+d-x = d by ring,eq_div_iff hd.ne'] at hgv
  have hu' : u ∈ Ioo a b := Ioo_subset_Ioo h1.1.le hx.2 hu
  have hv' : v ∈ Ioo a b := Ioo_subset_Ioo hx.1 h2.2.le hv
  have sg := same_sign cg (fun _ h => hg.no_zero hc h) hu' hv' (hu.2.trans hv.1).le
  have low (t) (ht : t ∈ Ioo a b) (hl : d ≤ depth a b t) : c * d^m * d ≤ |g t| * d :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.le hl m) hc.le).trans (hg t (Ioo_subset_Icc_self ht))) hd.le
  have lu := low u hu' (le_min (by linarith [hu.1]) (by linarith [hu.2]))
  have lv := low v hv' (le_min (by linarith [hv.1]) (by linarith [hv.2]))
  rcases sg with ⟨pu,pv⟩|⟨nu,nv⟩
  · rw [abs_of_pos pu] at lu
    rw [abs_of_pos pv] at lv
    rcases sf with ⟨h,_⟩|⟨_,h⟩
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [abs_of_neg nu] at lu
    rw [abs_of_neg nv] at lv
    rcases sf with ⟨_,h⟩|⟨h,_⟩
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)


theorem subdivide_derivative (hab : a < b) (hc : 0 < c)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : Power g m c a b) :
    Subdivide (Power f (m+1) (c / 2^(m+1))) 2 a b := by
  have inj {x y} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
      (eq : f x = f y) : False := by
    have sub := Icc_subset_Ioo hx.1 hy.2
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero hxy
      (cf.mono (sub.trans Ioo_subset_Icc_self)) eq
      (fun t ht => df t (sub (Ioo_subset_Icc_self ht)))
    exact hg.no_zero hc (sub (Ioo_subset_Icc_self ht)) ht'
  by_cases hz : ∃ x ∈ Ioo a b, f x = 0
  · obtain ⟨z,hz,h0⟩ := hz
    have l := Icc_subset_Icc (le_refl a) hz.2.le
    have r := Icc_subset_Icc hz.1.le (le_refl b)
    have lo := Ioo_subset_Ioo (le_refl a) hz.2.le
    have ro := Ioo_subset_Ioo hz.1.le (le_refl b)
    have left := power_step hc (cf.mono l) (cg.mono l) (fun t ht => df t (lo ht))
      (hg.sub hc.le le_rfl hz.2.le)
      (fun _ ht h => inj (lo ht) hz ht.2 (h.trans h0.symm))
    have right := power_step hc (cf.mono r) (cg.mono r) (fun t ht => df t (ro ht))
      (hg.sub hc.le hz.1.le le_rfl)
      (fun _ ht h => inj hz (ro ht) ht.1 (h0.trans h.symm))
    exact (sub_one hz.1 left).append (sub_one hz.2 right) (Ioo_subset_Icc_self hz)
  · push Not at hz
    exact (sub_one hab (power_step hc cf cg df hg hz)).weaken (by decide)

/-- A uniformly nonzero derivative of order m gives a lower bound on at most
2^m subintervals. Constants are uniform over the original closed interval. -/
def dropC (c : ℝ) : ℕ → ℝ
  | 0 => c
  | m+1 => dropC c m / 2^(m+1)

theorem dropC_pos (hc : 0 < c) (m : ℕ) : 0 < dropC c m := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [dropC]; positivity

theorem dropC_anti (hc : 0 < c) : Antitone (dropC c) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [dropC]
  exact div_le_self (dropC_pos hc m).le (one_le_pow₀ (by norm_num))

theorem from_derivative (hab : a < b) (hc : 0 < c) {F : ℕ → ℝ → ℝ}
    (cf : ∀ i ≤ m, ContinuousOn (F i) (Icc a b))
    (df : ∀ i < m, ∀ t ∈ Ioo a b, HasDerivAt (F i) (F (i+1) t) t)
    (hm : ∀ x ∈ Icc a b, c ≤ |F m x|) :
    Subdivide (Power (F 0) m (dropC c m)) (2^m) a b := by
  induction m generalizing F with
  | zero =>
    rw [pow_zero]
    exact sub_one hab (fun x hx => by simpa only [dropC,pow_zero,mul_one] using hm x hx)
  | succ m ih =>
    have h := ih (F := fun j => F (j+1)) (fun i hi => cf (i+1) (by omega))
      (fun i hi => df (i+1) (by omega)) hm
    rw [pow_succ,dropC]
    apply h.refine
    intro u v hu huv hv h1
    have sub := Icc_subset_Icc hu hv
    exact subdivide_derivative huv (dropC_pos hc _)
      ((cf 0 (by omega)).mono sub) ((cf 1 (by omega)).mono sub)
      (fun t ht => df 0 (by omega) t (Ioo_subset_Ioo hu hv ht)) h1

theorem uniform_power (hab : a < b) (hc : 0 < c) (hlen : b-a ≤ 1)
    (hmr : m ≤ r) {F : ℕ → ℝ → ℝ}
    (cf : ∀ i ≤ m, ContinuousOn (F i) (Icc a b))
    (df : ∀ i < m, ∀ t ∈ Ioo a b, HasDerivAt (F i) (F (i+1) t) t)
    (hm : ∀ x ∈ Icc a b, c ≤ |F m x|) :
    Subdivide (Power (F 0) r (dropC c r)) (2^r) a b := by
  apply ((from_derivative hab hc cf df hm).weaken
    (pow_le_pow_right₀ (by decide : 1 ≤ 2) hmr)).mono
  intro s t hs hst ht h x hx
  have hd : depth s t x ≤ 1 := (min_le_left _ _).trans (by linarith [hx.2])
  exact (mul_le_mul (dropC_anti hc hmr)
    (pow_le_pow_of_le_one (depth_nn hx) hd hmr)
    (pow_nonneg (depth_nn hx) _) (dropC_pos hc m).le).trans (h x hx)

end FiniteOrder
end ReturnLaws
