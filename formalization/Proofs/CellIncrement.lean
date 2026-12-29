module

public import Statement
public import Proofs.CellLagrange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Signed increments on a cell with no internal critical point -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}
variable {p q : ℝ → ℝ} {η : ℝ}

structure FixedSign (g : ℝ → ℝ) (l r : ℝ) : Prop where
  cont : ContinuousOn g (Icc l r)
  nz : ∀ x ∈ Ioo l r, g x ≠ 0

def Varies (f : ℝ → ℝ) (l r : ℝ) :=
  StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r)

namespace FixedSign

theorem product (h : FixedSign g l r) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    0 ≤ g x * g y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [mul_comm]; exact this hy hx (le_of_not_ge hxy)
  have hc := h.cont.mono (Icc_subset_Icc hx.1 hy.2)
  by_contra! hneg
  rcases mul_neg_iff.mp hneg with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hxy hc
      (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨h₂.le,h₁.le⟩)
    have ha : x < u := hu.1.lt_of_ne (by rintro rfl; exact h₁.ne' he)
    have hb : u < y := hu.2.lt_of_ne (by rintro rfl; exact h₂.ne he)
    exact h.nz u ⟨hx.1.trans_lt ha,hb.trans_le hy.2⟩ he
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc hxy hc
      (show (0:ℝ) ∈ Icc (g x) (g y) from ⟨h₁.le,h₂.le⟩)
    have ha : x < u := hu.1.lt_of_ne (by rintro rfl; exact h₁.ne he)
    have hb : u < y := hu.2.lt_of_ne (by rintro rfl; exact h₂.ne' he)
    exact h.nz u ⟨hx.1.trans_lt ha,hb.trans_le hy.2⟩ he

theorem cases (h : FixedSign g l r) :
    (∀ x ∈ Icc l r, 0 ≤ g x) ∨ ∀ x ∈ Icc l r, g x ≤ 0 := by
  by_cases h₀ : ∀ x ∈ Icc l r, 0 ≤ g x
  · exact .inl h₀
  push Not at h₀
  obtain ⟨t,ht,ht'⟩ := h₀
  right
  intro x hx
  exact nonpos_of_mul_nonneg_right (h.product ht hx) ht'

theorem varies (h : FixedSign g l r) (hf : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, HasDerivAt f (g t) t) : Varies f l r := by
  rcases h.cases with h₁|h₁
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf
    rw [interior_Icc]
    intro x hx
    rw [(hd _ hx).deriv]
    exact (h₁ _ (Ioo_subset_Icc_self hx)).lt_of_ne (h.nz x hx).symm
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hf
    rw [interior_Icc]
    intro x hx
    rw [(hd _ hx).deriv]
    exact (h₁ _ (Ioo_subset_Icc_self hx)).lt_of_ne (h.nz x hx)

theorem abs_order (h : FixedSign g l r) (hv : Varies g l r) :
    MonotoneOn (fun t => |g t|) (Icc l r) ∨ AntitoneOn (fun t => |g t|) (Icc l r) := by
  rcases h.cases with h₁|h₁ <;> rcases hv with hv|hv
  · left; intro x hx y hy hxy
    simp only [abs_of_nonneg (h₁ _ hx),abs_of_nonneg (h₁ _ hy)]
    exact hv.monotoneOn hx hy hxy
  · right; intro x hx y hy hxy
    simp only [abs_of_nonneg (h₁ _ hx),abs_of_nonneg (h₁ _ hy)]
    exact hv.antitoneOn hx hy hxy
  · right; intro x hx y hy hxy
    simp only [abs_of_nonpos (h₁ _ hx),abs_of_nonpos (h₁ _ hy)]
    exact neg_le_neg (hv.monotoneOn hx hy hxy)
  · left; intro x hx y hy hxy
    simp only [abs_of_nonpos (h₁ _ hx),abs_of_nonpos (h₁ _ hy)]
    exact neg_le_neg (hv.antitoneOn hx hy hxy)

end FixedSign


def Relative (g q : ℝ → ℝ) (l r η : ℝ) :=
  ∀ t ∈ Icc l r, |q t - g t| ≤ η * |g t|

theorem Relative.sign (h : Relative g q l r η) (hη : η < 1) (hg : FixedSign g l r)
    (hq : ContinuousOn q (Icc l r)) : FixedSign q l r := by
  refine ⟨hq,?_⟩
  intro t ht hz
  have he := h t (Ioo_subset_Icc_self ht)
  rw [hz,zero_sub,abs_neg] at he
  exact (mul_lt_of_lt_one_left (abs_pos.mpr (hg.nz _ ht)) hη).not_ge he

theorem Relative.increment (h : Relative g q l r η) (hg : FixedSign g l r)
    (hf : ContinuousOn f (Icc l r)) (hp : ContinuousOn p (Icc l r))
    (df : ∀ t ∈ Ioo l r, HasDerivAt f (g t) t)
    (dp : ∀ t ∈ Ioo l r, HasDerivAt p (q t) t)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |(p y - p x) - (f y - f x)| ≤ η * |f y - f x| := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this hy hx (le_of_not_ge hxy)
    rw [abs_sub_comm (f x) (f y)] at hh
    rwa [show p y-p x-(f y-f x) = -(p x-p y-(f x-f y)) by ring,abs_neg]
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  have hs := Icc_subset_Icc hx.1 hy.2
  have ht := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨s,hs',he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hxy (hf.mono hs)
    (fun _ ht' => df _ (ht ht')) (fun s => p s-f s) (fun s => q s-g s)
    ((hp.sub hf).mono hs) (fun _ ht' => (dp _ (ht ht')).fun_sub (df _ (ht ht')))
  rw [show p y-f y-(p x-f x) = (p y-p x)-(f y-f x) by ring] at he
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (hg.nz _ (ht hs')))
  rw [← abs_mul,he,abs_mul]
  apply (mul_le_mul_of_nonneg_left (h _ (Ioo_subset_Icc_self (ht hs'))) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

theorem FixedSign.sub_abs (hf : FixedSign f l r) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hle : |f x| ≤ |f y|) : |f y-f x| ≤ |f y| := by
  rcases hf.cases with h|h
  · rw [abs_of_nonneg (h _ hx),abs_of_nonneg (h _ hy)] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg (h _ hy)]
    exact sub_le_self _ (h _ hx)
  · rw [abs_of_nonpos (h _ hx),abs_of_nonpos (h _ hy),neg_le_neg_iff] at hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonpos (h _ hy)]
    linarith only [h _ hx]


theorem anchor_est (hlr : l < r) (hv : Varies (iteratedDeriv j f) l r)
    (hf : FixedSign (iteratedDeriv j f) l r) :
    anchor f j l r ∈ Icc l r ∧ ∀ x ∈ Icc l r,
      |iteratedDeriv j f (anchor f j l r)| ≤ |iteratedDeriv j f x| := by
  have hl := left_mem_Icc.mpr hlr.le
  have hr := right_mem_Icc.mpr hlr.le
  unfold anchor
  split_ifs with h
  · refine ⟨hl,?_⟩
    intro x hx
    rcases hf.abs_order hv with hm|hm
    · exact hm hl hx hx.1
    · exact h.trans (hm hx hr hx.2)
  · refine ⟨hr,?_⟩
    intro x hx
    rcases hf.abs_order hv with hm|hm
    · exact (le_of_not_ge h).trans (hm hl hx hx.1)
    · exact hm hx hr hx.2

theorem Relative.down (h : Relative g q l r η) (hη : 0 ≤ η)
    (hg : FixedSign g l r) (hf : FixedSign f l r) (hp : ContinuousOn p (Icc l r))
    (df : ∀ t ∈ Ioo l r, HasDerivAt f (g t) t)
    (dp : ∀ t ∈ Ioo l r, HasDerivAt p (q t) t)
    (ha : a ∈ Icc l r) (he : p a = f a) (hmin : ∀ x ∈ Icc l r, |f a| ≤ |f x|) :
    Relative f p l r η := by
  intro x hx
  have hh := h.increment hg hf.cont hp df dp ha hx
  rw [he,sub_sub_sub_cancel_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hf.sub_abs ha hx (hmin x hx)) hη)

end Cell
end ReturnLaws
