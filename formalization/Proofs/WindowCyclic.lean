module

public import Statement
public import Proofs.WindowFamily
public import Proofs.AiryPlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The first two coordinates in the cyclic basis -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {L : Row n}

theorem rows_fst (p q : Row 2) (v : Vec 2) : coordinate 0 (rows p q v) = p v := by
  simp [ReturnLaws.rows,outer,axis]

theorem rows_snd (p q : Row 2) (v : Vec 2) : coordinate 1 (rows p q v) = q v := by
  simp [ReturnLaws.rows,outer,axis]

theorem rows_id : rows (coordinate 0) (coordinate 1) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact Airy.planeVec_ext (rows_fst _ _ v) (rows_snd _ _ v)

theorem first (h : test A L T = 1) (v : Vec 2) : L (T (insertAt n 2 0 v)) = coordinate 0 v := by
  have hh := congrArg (fun U : Op 2 => coordinate 0 (U v)) h
  exact (rows_fst _ _ v).symm.trans hh

theorem second (h : test A L T = 1) (v : Vec 2) :
    L (A (T (insertAt n 2 0 v))) = coordinate 1 v := by
  have hh := congrArg (fun U : Op 2 => coordinate 1 (U v)) h
  exact (rows_snd _ _ v).symm.trans hh

theorem head_action (hs : SplitPair A T) (v : Vec 2) :
    A (T (insertAt n 2 0 v)) =
      T (insertAt n 2 0 (groupBlock 2 (T.inverse * A * T) v)) := by
  rw [← insert_top hs.1 hs.2.2.1,← mul_apply_eq_comp T,← mul_assoc,← mul_assoc,
    hs.2.1.1,one_mul,mul_apply_eq_comp]

theorem canonical (hs : SplitPair A T) (h : test A L T = 1) :
    (coordinate 0).comp (groupBlock 2 (T.inverse * A * T)) = coordinate 1 := by
  apply ContinuousLinearMap.ext
  intro v
  have he := second h v
  rw [head_action hs,first h] at he
  exact he

theorem two_entries {B : Op 2} (h : (coordinate 0).comp B = coordinate 1) :
    mat B 0 0 = 0 ∧ mat B 0 1 = 1 := by
  have hv (j) : mat B 0 j = coordinate 1 (axis j) := by
    rw [mat_entry]
    exact DFunLike.congr_fun h _
  simp [hv,axis]

theorem two_trace {B : Op 2} (h : (coordinate 0).comp B = coordinate 1) :
    (mat B).trace = coordinate 1 (B (axis 1)) := by
  rw [Matrix.trace_fin_two,(two_entries h).1,zero_add,mat_entry]
  rfl

theorem two_det {B : Op 2} (h : (coordinate 0).comp B = coordinate 1) :
    (mat B).det = -coordinate 1 (B (axis 0)) := by
  rw [Matrix.det_fin_two,(two_entries h).1,(two_entries h).2,zero_mul,one_mul,zero_sub,mat_entry]
  rfl

end Window
end ReturnLaws
