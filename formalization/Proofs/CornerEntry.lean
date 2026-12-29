module

public import Statement
public import Proofs.CornerEndpoints
public import Proofs.WindowLocality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Logarithms of the transfer entries for exterior sections -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem entry_log (hx : Leader (F s) (absc (F s)) 0)
    (hu : LineAt F P s) (hv : LineAt F P t) (he : x ≠ 0) :
    Real.log (((x • outer (P t).r (P s).l : Op k) (axis G.lo)) G.hi) =
      Real.log x + Real.log ((P s).l (axis G.lo)) + Real.log (coordinate G.hi (P t).r) := by
  change Real.log (coordinate G.hi ((x • outer (P t).r (P s).l : Op k) (axis G.lo))) = _
  have hp := hc.dual_head hx hu
  have hq := hc.tail_ne hv
  rw [smul_apply,outer,ContinuousLinearMap.smulRight_apply,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,Real.log_mul he (mul_ne_zero hp hq),Real.log_mul hp hq,add_assoc]

theorem empty_log {f : ℝ → Op k} (he : EqOn f F (Icc s t))
    (hp : Exterior f s t [] P) (hst : s ≤ t) (e : ℝ) :
    Real.log ((compose f e P t [] s (axis G.lo)) G.hi) = G.rightValue m t - G.leftValue m s := by
  have hr := exterior_nil.mp (exterior_eqOn hp he)
  obtain ⟨hx,hu⟩ := hr.2 s (left_mem_Icc.mpr hst)
  obtain ⟨hy,hv⟩ := hr.2 t (right_mem_Icc.mpr hst)
  rw [compose,hc.line_transport hr hst,hc.entry_log hx hu hv (Real.exp_pos _).ne',Real.log_exp]
  linear_combination hc.left_value hx hu + hc.right_value hy hv

theorem log_of_gain {W : Window k} (h₁ : W.p W.a = coordinate G.lo)
    (h₂ : W.p W.b = coordinate G.lo) (hu : LineAt F P W.a) (hv : LineAt F P W.b)
    (he : W.strength F e = Real.exp x) :
    W.gain F e P ≠ 0 ∧
    Real.log (W.gain F e P) = x + Real.log (coordinate G.lo (P W.a).r) -
      Real.log (coordinate G.lo (P W.b).r) := by
  have h₃ := hc.head_ne hu
  have h₄ := hc.head_ne hv
  have hp := (Real.exp_pos x).ne'
  rw [Window.gain,h₁,h₂,he,Real.log_div (mul_ne_zero hp h₃) h₄,Real.log_mul hp h₃,Real.log_exp]
  exact ⟨div_ne_zero (mul_ne_zero hp h₃) h₄,rfl⟩

end Chain

end Graded
end ReturnLaws
