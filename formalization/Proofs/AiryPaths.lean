module

public import Statement
public import Proofs.AiryDeform
public import Proofs.AiryChord

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Three ray directions and the two saddle representations -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def leftDir : ℂ := -2-I
def rightDir : ℂ := 3+2*I
def upDir : ℂ := 1+2*I

theorem sector_iff (d : ℂ) : Sector d ↔ d.re * (d.re^2-3*d.im^2) < 0 := by
  unfold Sector
  rw [show (d^3).re = d.re * (d.re^2-3*d.im^2) by
    simp only [pow_succ,pow_zero,mul_re,mul_im,one_re,one_im]; ring]

theorem left_sector : Sector leftDir := by norm_num [sector_iff,leftDir]
theorem right_sector : Sector rightDir := by norm_num [sector_iff,rightDir]

theorem left_path (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Sector (path leftDir (conj leftDir) s) := by
  rw [sector_iff]
  norm_num [path,line,leftDir]
  nlinarith [hs.1,hs.2]

theorem upper_path (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Sector (path rightDir upDir s) := by
  rw [sector_iff]
  norm_num [path,line,rightDir,upDir]
  apply mul_neg_of_pos_of_neg
  · linarith [hs.2]
  nlinarith [hs.1,hs.2]

theorem constant_path (hd : Sector d) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
    Sector (path d d s) := by simpa [path,line] using hd

theorem ray_conj (n : ℕ) (x : ℝ) (z d : ℂ) :
    conj (ray n x z d) = ray n x (conj z) (conj d) := by
  unfold ray
  rw [← integral_conj]
  simp [atom,cubic,line,map_ofNat,← exp_conj]

/-- Complex Airy solution before multiplication by the normalizing constant.
For n = 1 this is the negative of its derivative. -/
def contour (n : ℕ) := chord n leftDir rightDir

theorem contour_shift (n : ℕ) (x : ℝ) (z : ℂ) :
    contour n x = ray n x z rightDir - ray n x z leftDir := by
  obtain ⟨P,hP⟩ := (atom_diff n x).isExactOn_univ
  have hp := fun z => hP z (mem_univ _)
  unfold contour chord
  linear_combination (deform (constant_path right_sector) n x 0 z hp) -
    (deform (constant_path left_sector) n x 0 z hp)

theorem contour_vertical (n : ℕ) (x y : ℝ) :
    ((contour n x).im : ℂ) * (2*I) =
      ray n x y upDir - ray n x y (conj upDir) := by
  obtain ⟨P,hP⟩ := (atom_diff n x).isExactOn_univ
  have hp := fun z => hP z (mem_univ _)
  have he := deform left_path n x 0 0 hp
  have ha := deform upper_path n x 0 y hp
  rw [show ((contour n x).im : ℂ) * (2*I) = contour n x - conj (contour n x) by
    apply Complex.ext <;> simp; ring]
  unfold contour chord
  rw [map_sub,ray_conj,ray_conj,map_zero]
  -- The primitive at a real argument need not be real, so rotate both
  -- directions at the origin first and translate the resulting contour.
  have ht := deform upper_path n x 0 0 hp
  have hl := congrArg conj (add_right_cancel ht)
  rw [ray_conj,ray_conj,map_zero] at hl
  have hv : Sector (conj upDir) := by norm_num [sector_iff,upDir]
  rw [add_right_cancel he,hl]
  linear_combination ha - (deform (constant_path hv) n x 0 y hp)

end Airy
end ReturnLaws
