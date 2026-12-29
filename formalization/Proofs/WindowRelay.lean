module

public import Statement
public import Proofs.WindowChain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Propagation of a rank-one approximation through a single incident column -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

theorem outer_bound (v : Vec n) (l : Row n) : ‖outer v l‖ ≤ ‖v‖*‖l‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [outer,ContinuousLinearMap.smulRight_apply,norm_smul,mul_comm _ ‖v‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (l.le_opNorm x) (norm_nonneg _)

theorem outer_times (A : Op n) (v : Vec n) (l : Row n) : A * outer v l = outer (A v) l := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp,outer,outer,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply,map_smul]

theorem outer_mul {r w : Vec n} {l h : Row n} (hh : h w = 1) (x y : ℝ) :
    (x • outer r h) * (y • outer w l) = (x*y) • outer r l := by
  have he : outer r h w = r := by rw [outer,ContinuousLinearMap.smulRight_apply,hh,one_smul]
  rw [op_smul_mul,op_mul_smul,outer_times,he,smul_smul]

theorem outer_err {r w : Vec n} {l : Row n} (A : Op n) (x y : ℝ) :
    A * (x • outer w l) - (y*x) • outer r l = x • outer (A w - y • r) l := by
  rw [op_mul_smul,outer_times,mul_comm y x,← smul_smul,← op_smul_sub]
  congr 1
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply,outer,ContinuousLinearMap.smulRight_apply,smul_apply,smul_sub]
  rw [smul_comm (l z) y]

def relayCost (L M N K C : ℝ) := L*M + N*K*C

theorem relay {w z : Vec n} {l : Row n}
    (ha : ‖A - x • outer w l‖ ≤ M*η)
    (hb : ‖B w - y • z‖ ≤ C*η)
    (hl : ‖l‖ ≤ K) (hx : |x| ≤ N) (hu : ‖B‖ ≤ L) :
    ‖B*A - (y*x) • outer z l‖ ≤ relayCost L M N K C * η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B*(x • outer w l)) _).trans
  rw [← mul_sub,outer_err,norm_smul,Real.norm_eq_abs]
  have hk := (norm_nonneg _).trans hl
  have hn := (abs_nonneg _).trans hx
  have hm := (norm_nonneg _).trans hu
  have hg := (norm_nonneg _).trans hb
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hu ha (norm_nonneg _) hm))
    (mul_le_mul hx ((outer_bound _ _).trans (mul_le_mul hb hl (norm_nonneg _) hg))
      (norm_nonneg _) hn)).trans_eq (by unfold relayCost; ring)

theorem dyad_action {w z : Vec n} {l : Row n} (hw : ‖w‖ = 1) (ht : l w = 1)
    (he : ‖A - x • outer z l‖ ≤ M*η) : ‖A w - x • z‖ ≤ M*η := by
  have hh := (A - x • outer z l).le_of_opNorm_le he w
  rwa [sub_apply,smul_apply,outer,ContinuousLinearMap.smulRight_apply,ht,one_smul,hw,mul_one] at hh

end Window
end ReturnLaws
