module

public import Statement
public import Proofs.PhysicalLevel
public import Proofs.ReturnTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Inverting the action at scale α squared -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

/-- The scale-independent constants for inversion and for the physical location error. -/
def travel (M A W : ℝ) := M*(M+3+(|A|+1+W))
def locationCost (M A W δ : ℝ) :=
  M*(M+3+(M*travel M A W+M)*travel M A W)+Passage.Plant.reach M δ

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p T H W tol)
include h

theorem displacement (ha : a ∈ Icc P.u P.v) (hz : |z| ≤ |A|+1+W)
    (hv : |P.pivot δ S.e a - P.pivot δ S.e P.b - S.α^2*z| ≤ (M+3)*tol*S.α^2) :
    |a-P.b| ≤ travel M A W * S.α^2 := by
  have hp := h.ramp.pos
  have hs := sq_nonneg S.α
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ M+3) h.smallTol) hs
  have hq := mul_le_mul_of_nonneg_left hz hs
  rw [← abs_of_nonneg hs,← abs_mul,abs_of_nonneg hs] at hq
  unfold travel
  rw [mul_assoc M]
  apply (h.ramp.inverse h.side.b_mem ha).trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hd := hv.trans hr
  rw [abs_le] at hq hd ⊢
  constructor <;> linarith only [hd.1,hd.2,hq.1,hq.2]

theorem linear (ha : a ∈ Icc P.u P.v) (hz : |z| ≤ |A|+1+W)
    (hv : |P.pivot δ S.e a - P.pivot δ S.e P.b - S.α^2*z| ≤ (M+3)*tol*S.α^2)
    (hx : |x-a| ≤ Passage.Plant.reach M δ*S.e) :
    |x-P.b-S.α^2/P.lam P.b*z| ≤ locationCost M A W δ*tol*S.α^2 := by
  have hm := h.ramp.pos
  have hb := h.side.b_mem
  have hs := sq_nonneg S.α
  have ht := h.unit
  have hw := (abs_nonneg H).trans h.bound
  let J := travel M A W
  have hj : 0 < J := by unfold J travel; positivity
  have hd : |a-P.b| ≤ J * S.α^2 := h.displacement ha hz hv
  have hn := hd.trans (mul_le_mul_of_nonneg_left h.space hj.le)
  have hc := h.tiny.e_sq.trans h.space
  have he : |P.pivot δ S.e a - P.pivot δ S.e P.b - P.lam P.b * (a-P.b)| ≤
      (M*J+M)*J * tol * S.α^2 := by
    apply (h.ramp.taylor h.slope hb ha).trans
    apply (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hn hm.le)
      (mul_le_mul_of_nonneg_right hc hm.le)) hd (abs_nonneg _) (by positivity)).trans_eq
    ring
  have hl := (h.ramp.base _ hb).1
  have hlp := h.side.lam_pos hb
  have hy : |P.lam P.b*(a-P.b-S.α^2/P.lam P.b*z)| ≤ (M+3+(M*J+M)*J)*tol*S.α^2 := by
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hlp.ne']
    rw [abs_le] at he hv ⊢
    constructor <;> linarith only [he.1,he.2,hv.1,hv.2]
  rw [abs_mul,abs_of_pos hlp] at hy
  have hv' := mul_le_mul_of_nonneg_left hy hm.le
  rw [← mul_assoc] at hv'
  have hi := (le_mul_of_one_le_left (abs_nonneg _) hl).trans hv'
  have hf := hx.trans (mul_le_mul_of_nonneg_left h.spatial (reach_pos hm _).le)
  change _ ≤ (M*(M+3+(M*J+M)*J)+Passage.Plant.reach M δ)*tol*S.α^2
  rw [abs_le] at hi hf ⊢
  constructor <;> linarith only [hi.1,hi.2,hf.1,hf.2]

theorem position (hl : loss S.η T ≤ ↑A) (hw : (|A|+1+W+2)*tol ≤ μ)
    (ht : locationCost M A W δ*tol ≤ V) :
    T ≠ 0 ∧ ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ S.e x Y ∧ Outward Y.y x ∧
      |x-P.b-S.α^2/P.lam P.b*(-S.η*Real.log |T| - H)| ≤ V*S.α^2 := by
  obtain ⟨hT,hz⟩ := h.sublevel hl
  obtain ⟨a,ha,hv⟩ := h.locate hl hw
  obtain ⟨x,hx,Y,hY,ho,hc⟩ := h.contact (h.correct hl hw).1 a ha
  exact ⟨hT,x,hx,Y,hY,ho,(h.linear ha.1 hz hv hc).trans
    (mul_le_mul_of_nonneg_right ht (sq_nonneg _))⟩

end Reading

end Graded
end ReturnLaws
