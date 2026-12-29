module

public import Statement
public import Proofs.CellDescend

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Sensitivity of the normalized primitive on both sides of a root -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}
open Polynomial
variable {p q : Polynomial ℝ} {η K : ℝ}

def mass (g : ℝ → ℝ) (l r t : ℝ) := min |g t-g l| |g t-g r|
def margin (l r t : ℝ) := min (t-l) (r-t)

theorem mass_lip (g : ℝ → ℝ) (l r x y : ℝ) :
    mass g l r x ≤ mass g l r y + |g y-g x| := by
  rw [mass,mass,← min_add_add_right,abs_sub_comm (g y) (g x)]
  exact le_min ((min_le_left _ _).trans
    ((abs_sub_le _ (g y) _).trans_eq (add_comm _ _)))
    ((min_le_right _ _).trans ((abs_sub_le _ (g y) _).trans_eq (add_comm _ _)))

theorem margin_lip (l r x y : ℝ) :
    margin l r x ≤ margin l r y + |x-y| := by
  rw [margin,margin,← min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (by linarith only [le_abs_self (x-y)])
  · exact (min_le_right _ _).trans (by linarith only [neg_le_abs (x-y)])

theorem slope_on (df : ∀ t, HasDerivAt g (p.eval t) t) (hxy : x < y) :
    ∃ s ∈ Ioo x y, |g y - g x| = |p.eval s| * (y-x) := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope g (fun s => p.eval s) hxy
    (fun t _ => (df _).continuousAt.continuousWithinAt) (fun t _ => df t)
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  exact ⟨s,hs,by rw [← he,abs_mul,abs_of_pos (sub_pos.mpr hxy)]⟩

theorem mass_bound (h : Extrapolate n K) (hk : 1 ≤ K) (hp : p.natDegree ≤ n)
    (hm : OrderedAbs p l r) (df : ∀ t, HasDerivAt g (p.eval t) t) (hx : x ∈ Ioo l r) :
    mass g l r x ≤ K*|p.eval x| * margin l r x := by
  rcases le_total (x-l) (r-x) with hd|hd
  · obtain ⟨y,hy,he⟩ := slope_on df hx.1
    apply (min_le_left _ _).trans
    rw [margin,min_eq_left hd,he]
    exact mul_le_mul_of_nonneg_right (h.left hk hp hm hx hd (Ioo_subset_Icc_self hy))
      (sub_nonneg.mpr hx.1.le)
  · obtain ⟨y,hy,he⟩ := slope_on df hx.2
    apply (min_le_right _ _).trans
    rw [margin,min_eq_right hd,abs_sub_comm,he]
    exact mul_le_mul_of_nonneg_right (h.right hk hp hm hx hd (Ioo_subset_Icc_self hy))
      (sub_nonneg.mpr hx.2.le)

theorem Varies.inner (hg : Varies g l r) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (ht : t ∈ Icc x y) :
    |g t - g x| ≤ |g y - g x| ∧ |g t - g y| ≤ |g y - g x| := by
  have ht' := Icc_subset_Icc hx.1 hy.2 ht
  rcases hg with hm|hm
  · have h₁ := hm.monotoneOn hx ht' ht.1
    have h₂ := hm.monotoneOn ht' hy ht.2
    rw [abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    exact ⟨abs_sub_le_of_le_of_le h₁ h₂ le_rfl (h₁.trans h₂),
      abs_sub_le_of_le_of_le h₁ h₂ (h₁.trans h₂) le_rfl⟩
  · have h₁ := hm.antitoneOn hx ht' ht.1
    have h₂ := hm.antitoneOn ht' hy ht.2
    rw [abs_sub_comm (g y),abs_of_nonneg (sub_nonneg.mpr (h₂.trans h₁))]
    exact ⟨abs_sub_le_of_le_of_le h₂ h₁ (h₂.trans h₁) le_rfl,
      abs_sub_le_of_le_of_le h₂ h₁ le_rfl (h₂.trans h₁)⟩


theorem slope_between (df : ∀ t, HasDerivAt g (p.eval t) t) (hg : Varies g l r)
    (ht : t ∈ Icc l r) (hz : z ∈ Icc l r) (hne : z ≠ t) :
    ∃ s ∈ Ioo l r, |g z-g t| = |p.eval s| * |z-t| ∧
      |s-t| ≤ |z-t| ∧ |g s-g t| ≤ |g z-g t| := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨s,hs,he⟩ := slope_on df h
    refine ⟨s,Ioo_subset_Ioo hz.1 ht.2 hs,?_,?_,?_⟩
    · rw [abs_sub_comm,abs_sub_comm z,abs_of_pos (sub_pos.mpr h),he]
    · rw [abs_sub_comm z,abs_of_pos (sub_pos.mpr h)]
      exact abs_sub_le_of_le_of_le hs.1.le hs.2.le h.le le_rfl
    · rw [abs_sub_comm (g z)]
      exact (hg.inner hz ht (Ioo_subset_Icc_self hs)).2
  · obtain ⟨s,hs,he⟩ := slope_on df h
    refine ⟨s,Ioo_subset_Ioo ht.1 hz.2 hs,?_,?_,
      (hg.inner ht hz (Ioo_subset_Icc_self hs)).1⟩
    · rw [abs_of_pos (sub_pos.mpr h),he]
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact abs_sub_le_of_le_of_le hs.1.le hs.2.le le_rfl h.le

theorem relative_shift (h : Extrapolate n K) (hk : 1 ≤ K) (hp : p.natDegree ≤ n)
    (hm : OrderedAbs p l r) (df : ∀ t, HasDerivAt g (p.eval t) t)
    (hs : FixedSign (fun t => p.eval t) l r) (ht : t ∈ Icc l r) (hz : z ∈ Icc l r)
    (hη : 0 ≤ η) (he : η*(K+1) ≤ 1/2)
    (hb : |g z-g t| ≤ η*mass g l r t) :
    |z-t| ≤ 2*K*η*margin l r t := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hm₀ : 0 ≤ margin l r t := le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  by_cases hzt : z = t
  · rw [hzt,sub_self,abs_zero]; positivity
  have hg := hs.varies (f := g) (fun y _ => (df y).continuousAt.continuousWithinAt)
    (fun y _ => df y)
  obtain ⟨s,hsi,hd,hu,hv⟩ := slope_between df hg ht hz hzt
  have hp' : 0 < |p.eval s| := abs_pos.mpr (hs.nz _ hsi)
  have h₁ : mass g l r t ≤ K*|p.eval s| * (margin l r t + |z-t|) + |g z-g t| := by
    refine (mass_lip _ _ _ _ s).trans (add_le_add ?_ hv)
    apply (mass_bound h hk hp hm df hsi).trans
    exact mul_le_mul_of_nonneg_left ((margin_lip _ _ s t).trans (add_le_add le_rfl hu))
      (by positivity)
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left h₁ hη)
  have h₃ := mul_le_mul_of_nonneg_right he (abs_nonneg (g z-g t))
  rw [hd] at h₂ h₃
  apply le_of_mul_le_mul_left _ hp'
  linarith only [h₂,h₃]

end Cell
end ReturnLaws
