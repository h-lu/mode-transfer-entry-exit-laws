module

public import Statement
public import Proofs.PhysicalReading
public import Proofs.FlatCurrentZero

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An upper tail estimate including zeros of the tested entry -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p T H W tol)
include h

theorem delay_inside (hs : M*(|A|+1)*tol < μ) :
    P.b+A*S.α^2 ∈ Ioo P.u P.v := by
  have ha := abs_nonneg A
  have hx := h.unit
  have hm := le_mul_of_one_le_left (by positivity : 0 ≤ |A|+1) h.ramp.large
  have hd : |A*S.α^2| < μ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg S.α)]
    exact lt_of_le_of_lt (mul_le_mul (by linarith only [hm]) h.space (sq_nonneg _)
      (by have := h.ramp.pos; positivity)) hs
  have hμ := h.reserve
  have hz := (le_mul_of_one_le_left (by positivity : 0 ≤ 5*μ) h.ramp.large).trans h.finish
  rw [abs_lt] at hd
  exact ⟨by linarith only [hd.1,h.spare],by linarith only [hd.2,hz,hμ]⟩

theorem delay_budget (ht : P.b+A*S.α^2 ∈ Icc P.u P.v) :
    |P.pivot δ S.e (P.b+A*S.α^2) - P.cutShift (P.rate S.e)| ≤ M*(|A|+1)*S.α^2 := by
  have ha := (h.ramp.action_limit h.side h.rate).dist ht h.side.b_mem
  rw [Real.norm_eq_abs,h.rate.one_cut h.side.entry h.side.b_mem,h.side.vanish,zero_add,
    add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg S.α)] at ha
  have hp := (h.ramp.change _ ht).trans (mul_le_mul_of_nonneg_left h.tiny.e_sq h.ramp.pos.le)
  exact (abs_sub_le _ _ _).trans ((add_le_add hp ha).trans_eq (by ring))

theorem delayed_factor (hl : ↑(W+M*(|A|+1)+3) < loss S.η T)
    (ht : P.b+A*S.α^2 ∈ Icc P.u P.v) (hs : Real.exp (-1/S.η) ≤ S.η) :
    Real.exp (P.pivot δ S.e (P.b+A*S.α^2)/S.e) * |P.retune f S.e (p*T)| ≤ S.η := by
  by_cases hT : T = 0
  · simpa [retune,hT] using h.tiny.eta_pos.le
  have ha : P.retune f S.e (p*T) ≠ 0 := retune_ne (mul_ne_zero h.nonzero hT)
  simp only [loss,hT,↓reduceIte,WithTop.coe_lt_coe] at hl
  have hh := mul_le_mul_of_nonneg_right (show M*(|A|+1)+3 ≤ -S.η*Real.log |T|-H by
    linarith only [hl,(abs_le.mp h.bound).2]) (sq_nonneg S.α)
  have hc := (abs_le.mp (h.phase hT)).1
  have hp := (abs_le.mp (h.delay_budget ht)).2
  have hx := mul_le_mul_of_nonneg_right h.smallTol (sq_nonneg S.α)
  apply le_trans _ hs
  rw [← Real.exp_log (abs_pos.mpr ha),← Real.exp_add,Real.exp_le_exp,Scale.η,div_div_eq_mul_div,
    le_div_iff₀ h.tiny.eps,add_mul,div_mul_cancel₀ _ h.tiny.eps.ne']
  unfold costReal at hc
  linarith only [hh,hc,hp,hx]

end Reading

end Graded
end ReturnLaws
