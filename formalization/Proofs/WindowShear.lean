module

public import Statement
public import Proofs.WindowSmooth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact state after eliminating the first derivative in the cyclic chart -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def shear (a : ℝ) := rows (coordinate 0) (coordinate 1 - a • coordinate 0)

theorem shear_fst (a : ℝ) (v : Vec 2) : coordinate 0 (shear a v) = coordinate 0 v :=
  rows_fst _ _ _

theorem shear_snd (a : ℝ) (v : Vec 2) :
    coordinate 1 (shear a v) = coordinate 1 v - a * coordinate 0 v :=
  rows_snd _ _ _

theorem shear_eq {a b : ℝ} (hab : a+b = 0) : shear a * shear b = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [one_apply_eq_self,mul_apply_eq_comp]
  apply Airy.planeVec_ext
  · rw [shear_fst,shear_fst]
  rw [shear_snd,shear_snd,shear_fst]
  linear_combination -coordinate 0 x * hab

theorem shear_valid (a : ℝ) : InversePair (shear a) (shear (-a)) :=
  ⟨shear_eq (add_neg_cancel _),shear_eq (neg_add_cancel _)⟩

theorem shear_cd : ContDiff ℝ ∞ shear := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact contDiffAt_const.add
    (cd_outer (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)) contDiffAt_const)

def state (W : Window n) (f : ℝ → Op n) (η t : ℝ) :=
  shear (W.traceCoeff f η t/2) * W.chart f η t

theorem state_fst (W : Window n) (f : ℝ → Op n) (η t : ℝ) (v : Vec 2) :
    coordinate 0 (W.state f η t v) = coordinate 0 v := by
  rw [state,mul_apply_eq_comp,shear_fst,chart,rows_fst]

theorem state_snd (W : Window n) (f : ℝ → Op n) (η t : ℝ) (v : Vec 2) :
    coordinate 1 (W.state f η t v) =
      coordinate 0 (W.M f η t v) - (W.traceCoeff f η t / 2)*coordinate 0 v := by
  rw [state,mul_apply_eq_comp,shear_snd,chart,rows_fst,rows_snd]
  rfl

theorem chart_row (hv : InversePair (W.chart f η t) (W.chart f η t).inverse) (v : Vec 2) :
    W.scalar f η t (axis 0) * coordinate 0 v + W.traceCoeff f η t * coordinate 0 (W.M f η t v) =
    coordinate 0 (W.M f η t (W.M f η t v)) + η * coordinate 0 (deriv (W.M f η) t v) := by
  have he : W.chart f η t v = Airy.planeVec (coordinate 0 v) (coordinate 0 (W.M f η t v)) := by
    apply Airy.planeVec_ext
    · rw [chart,rows_fst,Airy.fst_planeVec]
    rw [chart,rows_snd,Airy.snd_planeVec]
    rfl
  have hx : W.scalar f η t (W.chart f η t v) =
      coordinate 0 (W.M f η t (W.M f η t v)) + η * coordinate 0 (deriv (W.M f η) t v) := by
    have hu : (W.chart f η t).inverse (W.chart f η t v) = v := by
      rw [← mul_apply_eq_comp,hv.2,one_apply_eq_self]
    unfold scalar
    simp only [ContinuousLinearMap.comp_apply,hu,add_apply,mul_apply_eq_comp,smul_apply,
      map_add,map_smul,smul_eq_mul]
  rw [← hx,he,Airy.planeVec,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    traceCoeff,mul_comm (coordinate 0 v),mul_comm (coordinate 0 (W.M f η t v))]

namespace Coefficients
variable {q : Site} (hh : W.Coefficients F q)
include hh

theorem state_cd : ContDiffAt ℝ ∞
    (fun u : Site => W.state (F u.1.1) u.1.2 u.2) q := by
  have ht := shear_cd.contDiffAt.comp q (hh.trace.div_const 2)
  exact ht.mul hh.chart

theorem state_inv :
    InversePair (W.state (F q.1.1) q.1.2 q.2) (W.state (F q.1.1) q.1.2 q.2).inverse := by
  have hi := (shear_valid (W.traceCoeff (F q.1.1) q.1.2 q.2/2)).prod hh.valid
  change InversePair (shear _ * W.familyChart F q.1 q.2) (shear _ * W.familyChart F q.1 q.2).inverse
  rw [hi.inv_eq]
  exact hi

end Coefficients

end Window
end ReturnLaws
