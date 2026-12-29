module

public import Statement
public import Proofs.GradeArray
public import Proofs.GradeScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform regular neighborhoods of the limiting matrices on both sides -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Spectral

def sides : Set ℝ := {-1,1}

theorem sides_finite : sides.Finite := by simp [sides]
theorem side_cases (hs : σ ∈ sides) : σ = -1 ∨ σ = 1 := by simpa [sides] using hs

theorem side_mem (ht : t ≠ 0) : sgn t ∈ sides := by
  rcases lt_or_gt_of_ne ht with h|h
  · simp [sgn,Real.sign_of_neg h,sides]
  simp [sgn,Real.sign_of_pos h,sides]

theorem sgn_mul_abs (t : ℝ) : sgn t * |t| = t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [sgn,Real.sign_of_neg h,abs_of_neg h]
  · simp
  simp [sgn,Real.sign_of_pos h,abs_of_pos h]

def orient (G : Graded n g q) (σ : ℝ) : Test g :=
  if σ < 0 then colTest G.lo else rowTest G.hi

def limits (G : Graded n g q) (a b σ : ℝ) : Set (Op g) :=
  Function.uncurry (G.limiting σ) '' (Icc 0 (b-a) ×ˢ Icc a b)

theorem Short.limits_compact (hs : G.Short k a b) (σ : ℝ) : IsCompact (G.limits a b σ) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (fun p hp => (hs.limiting_smooth hp.2 σ p.1).continuousAt.continuousWithinAt)

theorem Short.left (hs : G.Short k a b) (hx : x ∈ Icc a b) (r : ℝ) :
    Good (colTest G.lo) (G.limiting (-1) r x) 0 ∧
      (choose (colTest G.lo) (G.limiting (-1) r x)).1 = axis G.lo := by
  refine Spectral.left (l := -1 * G.slope G.lo x) ?_ (hs.limiting_left hx _ _)
  apply limiting_leader (hs.shape hx)
  rw [show (-1:ℝ) • G.D₀ x = -G.D₀ x by ext v j; simp]
  simpa only [neg_mul,one_mul] using (hs.2 _ hx).1.2.2

theorem Short.right (hs : G.Short k a b) (hx : x ∈ Icc a b) (r : ℝ) :
    Good (rowTest G.hi) (G.limiting 1 r x) 0 ∧
      ∃ c : ℝ, 0 < c ∧ (choose (rowTest G.hi) (G.limiting 1 r x)).2 = c • coordinate G.hi := by
  refine Spectral.right (l := 1 * G.slope G.hi x) ?_ (hs.limiting_right hx _ _)
  apply limiting_leader (hs.shape hx)
  simpa only [one_smul,one_mul] using (hs.2 _ hx).1.2.1

theorem Short.limit_good (hs : G.Short k a b) (hσ : σ ∈ sides) :
    ∀ A ∈ G.limits a b σ, Good (G.orient σ) A 0 := by
  rintro _ ⟨⟨r,x⟩,hx,rfl⟩
  rcases side_cases hσ with rfl|rfl
  · simpa [orient] using (hs.left hx.2 r).1
  simpa [orient,not_lt.mpr zero_le_one] using (hs.right hx.2 r).1


def Tubes (G : Graded n g q) (a b δ γ C : ℝ) :=
  ∀ σ ∈ sides, Tube (G.orient σ) (G.limits a b σ) δ γ C

theorem Short.tubes (hs : G.Short k a b) :
    ∃ δ > 0, ∃ γ > 0, ∃ C ≥ 1, G.Tubes a b δ γ C := by
  have ht (σ) (hσ : σ ∈ sides) := Spectral.tube (hs.limits_compact σ) (hs.limit_good hσ)
  obtain ⟨d,hd,h₁⟩ := ht (-1) (by simp [sides])
  obtain ⟨e,he,h₂⟩ := ht 1 (by simp [sides])
  obtain ⟨C,hC,hC'⟩ := (h₁.and h₂).exists
  obtain ⟨δ,hL,hR⟩ := (hC.and hC').exists
  refine ⟨δ,hL.rad,min d e,lt_min hd he,C,hL.pos,?_⟩
  intro σ hσ
  rcases side_cases hσ with rfl|rfl
  · exact ⟨hL.rad,lt_min hd he,hL.pos,fun A ha B hb =>
      (hL.good A ha B hb).mono (min_le_left _ _),hL.bound,hL.lip,hL.absc⟩
  exact ⟨hR.rad,lt_min hd he,hR.pos,fun A ha B hb =>
    (hR.good A ha B hb).mono (min_le_right _ _),hR.bound,hR.lip,hR.absc⟩

theorem limit_mem (G : Graded n g q) (hr : r ∈ Icc 0 (b-a)) (hx : x ∈ Icc a b) (σ : ℝ) :
    G.limiting σ r x ∈ G.limits a b σ := ⟨(r,x),⟨hr,hx⟩,rfl⟩

theorem Short.limit_base (hs : G.Short k a b) (σ : ℝ) :
    G.limiting σ 0 G.c ∈ G.limits a b σ :=
  G.limit_mem ⟨le_rfl,sub_nonneg.mpr (hs.center.1.trans hs.center.2).le⟩
    (Ioo_subset_Icc_self hs.center) σ

end Graded
end ReturnLaws
