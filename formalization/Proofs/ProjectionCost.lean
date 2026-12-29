module

public import Statement
public import Proofs.GapUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## From a tested row and a damped complement to a full vector estimate -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

namespace Projection
variable {U V : Vec n →L[ℝ] ℝ} {u v z : Vec n} {A E : ℝ}

theorem row_error (hu : ‖U‖ ≤ M) (hv : ‖V - U‖ ≤ C * e)
    (hs : ‖u - v‖ ≤ E) (hm : 0 ≤ M) (ht : |V u - A| ≤ L * E) :
    |U v - A| ≤ M*E + C*e*‖u‖ + L*E := by
  apply (abs_sub_le _ (V u) _).trans
  refine add_le_add ((abs_sub_le _ (U u) _).trans (add_le_add ?_ ?_)) ht
  · rw [abs_sub_comm,← map_sub,← Real.norm_eq_abs]
    exact (U.le_of_opNorm_le hu _).trans (mul_le_mul_of_nonneg_left hs hm)
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (V-U).le_of_opNorm_le hv _

theorem row_size (hu : ‖U‖ ≤ M) (hs : ‖u - v‖ ≤ E) (hm : 0 ≤ M)
    (he : e ∈ Ioc 0 1) :
    e*|U v| ≤ M*e*‖u‖ + M*E := by
  have hv : ‖v‖ ≤ ‖u‖ + E := (norm_le_norm_sub_add _ u).trans (by
    rw [norm_sub_rev,add_comm]; exact add_le_add le_rfl hs)
  rw [← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((U.le_of_opNorm_le hu v).trans
    (mul_le_mul_of_nonneg_left hv hm)) he.1.le).trans
  rw [mul_add,mul_add]
  linarith only [mul_le_of_le_one_left (mul_nonneg hm ((norm_nonneg _).trans hs)) he.2]

open Arc

def fee (M C : ℝ) := filterCost M * M + C

def loss (M L : ℝ) := 1 + filterCost M * (M+1) + M + L

theorem full (hz : ‖z‖ = 1) (hu : ‖U‖ ≤ M) (hv : ‖V - U‖ ≤ C * e)
    (hs : ‖u - v‖ ≤ E) (hm : 0 < M) (he : e ∈ Ioc 0 1) (ht : |V u - A| ≤ L * E)
    (hd : ‖v - U v • z‖ ≤ filterCost M * (e*|U v| + E)) :
    ‖u - A • z‖ ≤ fee M C*e*‖u‖ + loss M L*E := by
  have hc : ‖U v • z - A • z‖ ≤ M*E + C*e*‖u‖ + L*E := by
    rw [← sub_smul,norm_smul,hz,mul_one,Real.norm_eq_abs]
    exact row_error hu hv hs hm.le ht
  have hh := hd.trans (mul_le_mul_of_nonneg_left
    (add_le_add (row_size hu hs hm.le he) le_rfl) (filter_pos hm).le)
  apply (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
  apply (add_le_add hs ((norm_sub_le_norm_sub_add_norm_sub _ (U v • z) _).trans
    (add_le_add hh hc))).trans_eq
  unfold fee loss
  ring

theorem absorb {j : ℕ} {B : ℝ} (hz : ‖z‖ = 1)
    (ht : ‖u - A • z‖ ≤ C*e*‖u‖ + L*e^(j+1)) (ha : |A| ≤ B*e^j)
    (he : 0 < e) (hc : 0 < C) (hs : C*e ≤ 1/2) :
    ‖u - A • z‖ ≤ (2*(C*B+L))*e^(j+1) := by
  have hu : ‖u‖ ≤ ‖u - A • z‖ + B*e^j :=
    (norm_le_norm_sub_add _ (A • z)).trans (by
      rw [norm_smul,hz,mul_one,Real.norm_eq_abs]; exact add_le_add le_rfl ha)
  have hh := mul_le_mul_of_nonneg_left hu (mul_pos hc he).le
  rw [pow_succ] at ht ⊢
  linarith only [ht,hh,mul_le_mul_of_nonneg_right hs (norm_nonneg (u - A • z))]

end Projection

end Passage
end ReturnLaws
