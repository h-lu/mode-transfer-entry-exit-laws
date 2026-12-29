module

public import Statement
public import Proofs.WindowRelay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The chronological coefficient and its reciprocal before inserting the cosines -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

def totalGain (f : ℝ → Op n) (η : ℝ) (p : ℝ → Line n) (t : ℝ) :
    List (Window n) → ℝ → ℝ
  | [], s => lineGain p s t
  | W :: ws, s => totalGain f η p t ws W.b * (W.gain f η p * lineGain p s W.a)

theorem Route.compose_eq (h : Route f η C s t ws) (hp : Exterior f s t ws p) :
    compose f η p t ws s = totalGain f η p t ws s • outer (p t).r (p s).l := by
  induction ws generalizing s with
  | nil => exact map_scalar p t s
  | cons W ws ih =>
    obtain ⟨ha,hb⟩ := h.cuts hp
    rw [compose,ih h.tail (h.order.take hp).2,convert_eq,map_scalar,mul_assoc,
      outer_mul ha.1.2.2,outer_mul hb.1.2.2,totalGain]

theorem Route.factor (h : Route f η C s t ws) (hp : Exterior f s t ws p) :
    Factor (totalGain f η p t ws s) (productCap C ws) := by
  induction ws generalizing s with
  | nil => exact h.last.factor p (exterior_nil.mp hp)
  | cons W ws ih =>
    obtain ⟨ha,hb⟩ := h.cuts hp
    obtain ⟨hl,hr⟩ := h.order.take hp
    exact (ih h.tail hr).mul ((h.window.factors p ha hb).mul (h.head.factor p hl))

theorem Route.dual (h : Route f η C s t ws) (hp : Exterior f s t ws p) :
    ‖(p s).l‖ ≤ C := by
  cases ws with
  | nil => exact h.last.dual p (exterior_nil.mp hp)
  | cons W ws => exact h.head.dual p (h.order.take hp).1

theorem Route.entry (h : Route f η C s t ws) (hp : Exterior f s t ws p) (i j : Fin n) :
    (compose f η p t ws s (axis i)) j = totalGain f η p t ws s *
      ((p s).l (axis i) * (p t).r j) := by
  rw [h.compose_eq hp,smul_apply,outer,ContinuousLinearMap.smulRight_apply]
  simp

theorem osc_cons (W : Window n) (ws : List (Window n)) (f : ℝ → Op n) (η : ℝ) :
    oscillation f η (W::ws) = W.cosine f η * oscillation f η ws := by simp [oscillation]

theorem osc_le (ws : List (Window n)) (f : ℝ → Op n) (η : ℝ) :
    |oscillation f η ws| ≤ 2^ws.length := by
  induction ws with
  | nil => simp [oscillation]
  | cons W ws ih =>
    rw [osc_cons,abs_mul,List.length_cons,pow_succ',mul_comm (2:ℝ),mul_comm |W.cosine f η|]
    exact mul_le_mul ih (W.cos_bound _ _) (abs_nonneg _) (by positivity)

end Window
end ReturnLaws
