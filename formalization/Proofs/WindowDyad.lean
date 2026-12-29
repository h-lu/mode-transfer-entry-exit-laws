module

public import Statement
public import Proofs.WindowBridge
public import Proofs.WindowIncident

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The scalar conversion and the nonoscillatory change of columns -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def columnPair (Q : ℝ → ℝ) (a b : ℝ) : Op 2 :=
  outer (axis 0 + Real.sqrt (Q b) • axis 1)
    ((1/2:ℝ) • (coordinate 0 + (Real.sqrt (Q a))⁻¹ • coordinate 1))

def link (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  (W.state f η W.b).inverse * columnPair (W.Q f η) W.a W.b * W.state f η W.a

def ratio (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  (W.Q f η W.a / W.Q f η W.b) ^ (1/4:ℝ)

def strength (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  Real.exp (W.H f η) * W.ratio f η

theorem nested (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (Real.sqrt x / Real.sqrt y) = (x/y) ^ (1/4:ℝ) := by
  rw [← Real.sqrt_div hx]
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (div_nonneg hx hy)]
  norm_num

theorem pairModel_eq (ha : 0 ≤ W.Q f η W.a) (hb : 0 ≤ W.Q f η W.b) :
    W.pairModel f η = (W.cosine f η * W.strength f η) • W.link f η := by
  unfold pairModel change Airy.bridge
  dsimp only
  rw [nested ha hb,op_mul_smul,op_smul_mul,smul_smul]
  change (Real.exp (W.H f η) * (2 * W.ratio f η * Real.cos (W.phase f η/η))) • W.link f η = _
  rw [cosine,strength]
  congr 1
  ring

theorem col_action {Q : ℝ → ℝ} (ha : 0 < Q a) (b : ℝ) :
    columnPair Q a b (axis 0 + Real.sqrt (Q a) • axis 1) =
    axis 0 + Real.sqrt (Q b) • axis 1 := by
  have hp := Real.sqrt_pos_of_pos ha
  rw [columnPair,outer,ContinuousLinearMap.smulRight_apply]
  suffices ((1/2:ℝ) • (coordinate 0 + (Real.sqrt (Q a))⁻¹ • coordinate 1 : Row 2))
      (axis 0 + Real.sqrt (Q a) • axis 1) = 1 by rw [this,one_smul]
  simp [axis,hp.ne']
  ring

theorem link_zero (ha : W.Cyclic f W.a) (hb : W.Cyclic f W.b)
    (hl : 0 < W.Q f 0 W.a) (hr : 0 < W.Q f 0 W.b)
    (hi : InversePair (W.state f 0 W.b) (W.state f 0 W.b).inverse) :
    W.link f 0 (ray f W.a) = ray f W.b := by
  rw [link,mul_apply_eq_comp,mul_apply_eq_comp,ha.slope hl.le,col_action hl,← hb.slope hr.le,
    ← mul_apply_eq_comp,hi.2,one_apply_eq_self]

theorem cos_bound (W : Window n) (f : ℝ → Op n) (η : ℝ) : |W.cosine f η| ≤ 2 := by
  rw [cosine,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

end Window
end ReturnLaws
