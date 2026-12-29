module

public import Statement
public import Proofs.BranchSlices
public import Proofs.BranchRotation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Positive half-action and its real quadrature -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def height (d : Fin k → ℝ) (t : ℝ) := (shift d 1 t).re
def density (d : Fin k → ℝ) (y : ℝ) := (∏ j, (y-d j)) ^ (-2/(k:ℝ))
def width (d : Fin k → ℝ) (y : ℝ) := (∏ j, (y-d j)) ^ (-(k:ℝ)⁻¹)

theorem real_height (hk : 0 < k) (d : Fin k → ℝ) (t : ℝ) :
    (height d t:ℂ) = shift d 1 t := by
  have h := (positive hk (line d t) zero_lt_one).2
  rw [Complex.ofReal_one] at h
  exact Complex.ext rfl h.symm

theorem height_eq (hk : 0 < k) (d : Fin k → ℝ) (t : ℝ) :
    ∏ j, (height d t - t*d j) = 1 := by
  have hh : product (line d t) (height d t) = 1 := by
    rw [real_height hk]; exact (top hk _ _).root
  rw [product_real] at hh
  exact Complex.ofReal_eq_one.mp hh

namespace Peak
variable (hd : Peak d i)
include hd

theorem height_pos (t : ℝ) : 0 < height d t := by
  have hp := (positive (Nat.zero_lt_of_lt i.isLt) (line d t) zero_lt_one).1 i
  rwa [line,hd.zero,mul_zero,Complex.ofReal_one] at hp

theorem product_pos (hy : 0 < y) : 0 < ∏ j, (y-d j) :=
  Finset.prod_pos fun j _ => sub_pos.mpr ((hd.nonpos j).trans_lt hy)

theorem width_pos (hy : 0 < y) : 0 < width d y := Real.rpow_pos_of_pos (hd.product_pos hy) _

theorem width_sq (hy : 0 < y) : width d y ^ 2 = density d y := by
  rw [width,density,← Real.rpow_mul_natCast (hd.product_pos hy).le]
  congr 1
  push_cast
  ring

theorem under (hy : 0 < y) (ht : 0 < t) : t*y < height d t ↔ t < width d y := by
  have hk := Nat.zero_lt_of_lt i.isLt
  have hp := hd.product_pos hy
  have he : t < width d y ↔ (∏ j, (t*y-t*d j)) < 1 := by
    have hf : ∏ j, (t*y-t*d j) = t^k * ∏ j, (y-d j) := by
      simp only [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
    rw [hf,width,Real.rpow_neg hp.le,← Real.inv_rpow hp.le,
      Real.lt_rpow_inv_iff_of_pos ht.le (inv_pos.mpr hp).le (by positivity),
      Real.rpow_natCast,← one_div,lt_div_iff₀ hp]
  rw [he,← height_eq hk d t]
  have hs (x : ℝ) (hx : 0 < x) (j : Fin k) := sub_pos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos ht.le (hd.nonpos j)).trans_lt hx)
  constructor
  · intro hl
    exact Finset.prod_lt_prod_of_nonempty₀ (fun j _ => hs _ (mul_pos ht hy) j)
      (fun j _ => sub_lt_sub_right hl _) ⟨i,Finset.mem_univ i⟩
  · contrapose!
    intro hn
    exact Finset.prod_le_prod₀ (fun j _ => (hs _ (hd.height_pos t) j).le)
      (fun j _ => sub_le_sub_right hn _)

theorem quadrature (hk : 3 ≤ k) :
    IntegrableOn (density d) (Ioi 0) ∧
    action d 1 = (((1/2:ℝ) * ∫ y in Ioi (0:ℝ), density d y : ℝ) : ℂ) := by
  have hn : 0 < k := by omega
  have hc := shift_cont_slit hn d Complex.one_mem_slitPlane
  have hh : Continuous (height d) := Complex.continuous_re.comp hc
  have hi : IntegrableOn (height d) (Ioi 0) := (hd.integrable_of_cont hk hc).re
  obtain ⟨hv,he⟩ := layers hh (fun t _ => hd.height_pos t) hi
    (fun _ hy => hd.width_pos hy) (fun _ hy _ ht => hd.under hy ht)
  have hq : (fun y => width d y ^ 2) =ᵐ[volume.restrict (Ioi (0:ℝ))] density d :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hd.width_sq hy
  refine ⟨hv.congr hq,?_⟩
  rw [← integral_congr_ae hq,← he,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun t => (real_height hn d t).symm)

theorem scaled_quad (hk : 3 ≤ k) (ha : 0 < a) :
    action d a = ↑(a^(2/(k:ℝ))/2 * ∫ y in Ioi (0:ℝ), density d y : ℝ) := by
  rw [action_scale (by omega) d ha,← Complex.ofReal_cpow ha.le,(hd.quadrature hk).2,
    ← Complex.ofReal_mul]
  congr 1
  ring
end Peak

end Branch
end ReturnLaws
