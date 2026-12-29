module

public import Statement
public import Proofs.GradeJets
public import Proofs.Length

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Each term in the scale maximum, including both parameter slices -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def lengths (G : Graded n g q) (k : ℕ) (S : Scale q) : Set ℝ :=
  {d : ℝ | ∃ i j, ∃ l < G.count i j, ∃ e' ∈ ({0,S.e} : Set ℝ),
    d = |G.perturb (gradeOrder k) S.ξ e' i j l| ^ (1 / ((G.count i j - l : ℕ) : ℝ))}

theorem lengths_finite (G : Graded n g q) (k : ℕ) (S : Scale q) :
    (G.lengths k S).Finite := by
  simp only [lengths,ofPred_exists]
  apply finite_iUnion
  intro i
  apply finite_iUnion
  intro j
  have he : (Iio (G.count i j)).Finite := finite_Iio _
  have hv : ({0,S.e} : Set ℝ).Finite := by simp
  simp only [← ofPred_exists]
  let f := fun l e' => |G.perturb (gradeOrder k) S.ξ e' i j l| ^
    (1 / ((G.count i j - l : ℕ) : ℝ))
  apply (he.biUnion (t := fun l => f l '' ({0,S.e} : Set ℝ))
    (fun l _ => hv.image (f l))).subset
  rintro d ⟨l,hl,e',he',rfl⟩
  exact mem_biUnion hl (mem_image_of_mem _ he')

theorem lengths_nonempty (G : Graded n g q) (k : ℕ) (S : Scale q) :
    (G.lengths k S).Nonempty :=
  ⟨_,G.lo,G.lo,0,by unfold count; omega,0,by simp,rfl⟩

theorem size_pos (G : Graded n g q) (k : ℕ) (ζ : ℝ) (he : 0 < S.e) :
    0 < G.size k ζ S :=
  lt_max_of_lt_left (lt_max_of_lt_left (Real.rpow_pos_of_pos he _))

theorem size_le (he : S.e^ζ ≤ r) (hξ : ‖S.ξ‖ ≤ r)
    (hp : ∀ i j, ∀ l < G.count i j, ∀ e' ∈ ({0,S.e} : Set ℝ),
      |G.perturb (gradeOrder k) S.ξ e' i j l| ^ (1 / ((G.count i j - l : ℕ) : ℝ)) ≤ r) :
    G.size k ζ S ≤ r := by
  refine max_le (max_le he hξ) (csSup_le (G.lengths_nonempty k S) ?_)
  rintro d ⟨i,j,l,hl,e',he',rfl⟩
  exact hp i j l hl e' he'

namespace ScaleOK
variable (hs : G.ScaleOK k ζ L S)
include hs

theorem eps : 0 < S.e := hs.1
theorem pos : 0 < S.α := hs.2.1
theorem eta_pos : 0 < S.η := div_pos hs.eps (pow_pos hs.pos _)
theorem eps_le : S.e^ζ ≤ L*S.α :=
  (le_max_of_le_left (le_max_left _ _)).trans hs.2.2.2.1
theorem param_le : ‖S.ξ‖ ≤ L*S.α :=
  (le_max_of_le_left (le_max_right _ _)).trans hs.2.2.2.1
theorem upper : S.α ≤ L*G.size k ζ S := hs.2.2.2.2

theorem coefficient (i j : Fin g) (hl : l < G.count i j) (he : e ∈ ({0,S.e} : Set ℝ)) :
    |G.perturb (gradeOrder k) S.ξ e i j l| ≤ (L*S.α)^(G.count i j-l) := by
  have hx := le_csSup (G.lengths_finite k S).bddAbove
    (show _ ∈ G.lengths k S from ⟨i,j,l,hl,e,he,rfl⟩)
  rw [one_div] at hx
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) ((hx.trans (le_max_right _ _)).trans hs.2.2.2.1)
    (G.count i j-l)
  rwa [Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)] at hh

theorem eta_le : S.η ≤ L^2 * S.e^(1-2*ζ) := by
  have hp := hs.eps
  have ha := hs.pos
  have hb := pow_le_pow_left₀ (Real.rpow_pos_of_pos hp ζ).le hs.eps_le 2
  rw [mul_pow,mul_comm (L^2)] at hb
  rw [Scale.η,Real.rpow_sub hp,Real.rpow_one,mul_comm (2:ℝ) ζ,
    Real.rpow_mul hp.le,Real.rpow_two]
  field_simp
  exact hb

end ScaleOK


namespace ScaleOK
variable (hs : G.ScaleOK k ζ L S)
include hs

theorem scaled_coefficient (i j : Fin g) (hl : l < G.count i j) (he : e ∈ ({0,S.e} : Set ℝ)) :
    |G.perturb (gradeOrder k) S.ξ e i j l / S.α^(G.count i j-l)| ≤ L^(G.count i j-l) := by
  rw [abs_div,abs_of_pos (pow_pos hs.pos _),div_le_iff₀ (pow_pos hs.pos _),← mul_pow]
  exact hs.coefficient i j hl he

theorem eps_small (hr : ScaleRange k ζ L) (hu : S.e ≤ 1) : S.e ≤ L*S.α :=
  (show S.e ≤ S.e^ζ by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs.eps hu
      (hr.2.1.le.trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans hs.eps_le

end ScaleOK
end Graded

namespace ScaleRange
variable {k : ℕ} {ζ L : ℝ} (hr : ScaleRange k ζ L)
include hr

theorem pos (hk : 0 < k) : 0 < ζ := lt_of_lt_of_le (by positivity) hr.1
theorem gap : 0 < 1-2*ζ := by linarith only [hr.2.1]
theorem large : 1 ≤ L := hr.2.2
theorem mult : 0 < L := zero_lt_one.trans_le hr.large

end ScaleRange
end ReturnLaws
