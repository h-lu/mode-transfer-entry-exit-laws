module

public import Statement
public import Proofs.GradeEndLine
public import Proofs.ExteriorProjector

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The frozen endpoint tests and the canonical spectral projections -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Spectral Window

namespace Short
variable (hs : G.Short k a b)
include hs

theorem cold (hx : x ∈ Icc a b) (hn : x ≠ G.c) :
    G.EndLine 0 x (G.ends 0 x) ∧
      G.ends 0 x = G.normalizedEnd k (sgn (x-G.c)) (0,0,x) :=
  EndGood.selected_end (hs.end_good hx hn) (hs.split.self_of_nhds x hx) hs.subdim hn

theorem cold_left (hx : x ∈ Icc a b) (hl : x < G.c) :
    (G.ends 0 x).r = axis G.lo := by
  have he : G.endScale x (axis G.lo) = axis G.lo := by
    ext i
    change diagOp (fun i => |x-G.c| ^ G.power (x-G.c) i) (axis G.lo) i = _
    rw [diag_apply]
    by_cases hi : i = G.lo
    · rw [hi,power,ite_eq_left (sub_neg.mpr hl),sub_self,zpow_zero,one_mul]
    simp [axis,hi]
  rw [(hs.cold hx hl.ne).2]
  simp only [normalizedEnd,endFactor,endPair,hs.end_limit hx hl.ne,sgn,Real.sign_of_neg
    (sub_neg.mpr hl),orient,ite_eq_left (by norm_num : (-1:ℝ)<0),col_eq,
    (hs.left hx _).2,he]
  simp

theorem cold_right (hx : x ∈ Icc a b) (hr : G.c < x) :
    (G.ends 0 x).l = coordinate G.hi := by
  have he (z : Vec g) : coordinate G.hi ((G.endScale x).inverse z) = coordinate G.hi z := by
    have hv (p : Vec g) : G.endScale x p G.hi = p G.hi := by
      change diagOp (fun i => |x-G.c| ^ G.power (x-G.c) i) p G.hi = _
      rw [diag_apply,power,ite_eq_right (not_lt.mpr (sub_nonneg.mpr hr.le)),sub_self,
        zpow_zero,one_mul]
    exact (hv _).symm.trans (congrArg (fun p : Vec g => p G.hi) ((G.end_valid hr.ne').undo z))
  obtain ⟨c,hc,hv⟩ := (hs.right hx |x-G.c|).2
  rw [(hs.cold hx hr.ne').2]
  apply ContinuousLinearMap.ext
  intro z
  simp only [normalizedEnd,endFactor,endPair,hs.end_limit hx hr.ne',sgn,Real.sign_of_pos
    (sub_pos.mpr hr),orient,ite_eq_right (by norm_num : ¬(1:ℝ)<0),row_eq,hv,smul_apply,
    ContinuousLinearMap.comp_apply,he,smul_eq_mul]
  simp [hc.ne']

theorem cold_leader (hx : x ∈ Icc a b) (hn : x ≠ G.c) (J : ℕ) :
    Leader (G.star J 0 0 x) (absc (G.star J 0 0 x)) 0 := by
  have hl := (hs.cold hx hn).1.1
  rw [star_zero,hl.absc_eq]
  exact hl

theorem cold_projection (hx : x ∈ Icc a b) (hn : x ≠ G.c) (J : ℕ) :
    projector (G.star J 0 0 x) = outer (G.ends 0 x).r (G.ends 0 x).l := by
  obtain ⟨hl,he,_⟩ := (hs.cold hx hn).1
  have hv := he.normalize
  rw [← hl.absc_eq] at hv hl
  rw [star_zero,projector_eq hl hv]
  apply ContinuousLinearMap.ext
  intro z
  rw [outer,outer,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul,smul_smul,mul_comm,inv_mul_cancel_left₀
      (norm_ne_zero_iff.mpr he.ne)]

end Short

end Graded
end ReturnLaws
