module

public import Statement
public import Proofs.PhysicalReading

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Loss sublevels and admissible costs at the trial root -/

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

theorem sublevel (hl : loss S.η T ≤ ↑A) :
    T ≠ 0 ∧ |-S.η * Real.log |T| - H| ≤ |A|+1+W := by
  by_cases ht : T = 0
  · simp [loss,ht] at hl
  refine ⟨ht,?_⟩
  have h₀ := h.lower
  simp only [loss,ht,↓reduceIte,WithTop.coe_le_coe] at h₀ hl
  refine (abs_sub ..).trans (add_le_add (abs_le.mpr ⟨?_,?_⟩) h.bound)
  · linarith only [h₀,abs_nonneg A]
  linarith only [hl,le_abs_self A]

theorem bounded_cost (hl : loss S.η T ≤ ↑A)
    (hw : (|A|+1+W+2)*tol ≤ μ) :
    |costReal S.e (P.retune f S.e (p*T))| ≤ 2*μ := by
  obtain ⟨ht,hv⟩ := h.sublevel hl
  have hc := h.phase ht
  have ha := sq_nonneg S.α
  have hz := h.smallTol
  have hW := (abs_nonneg _).trans h.bound
  have hh := mul_le_mul_of_nonneg_left hv ha
  rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha] at hh
  have hx := mul_le_mul_of_nonneg_left h.space (by positivity : 0 ≤ |A|+1+W+2)
  have hy := mul_le_mul_of_nonneg_right hz ha
  rw [abs_le] at hc hh
  have ho := abs_le.mp h.oldShift
  rw [abs_le]
  constructor <;> linarith only [hw,hx,hy,hc.1,hc.2,hh.1,hh.2,ho.1,ho.2]

theorem correct (hl : loss S.η T ≤ ↑A)
    (hw : (|A|+1+W+2)*tol ≤ μ) :
    P.amp δ S.e χ ≠ 0 ∧ sgn (P.amp δ S.e χ) = sgn (P.retune f S.e (p*T)) ∧
    |costReal S.e (P.amp δ S.e χ) - costReal S.e (P.retune f S.e (p*T))| ≤ S.e*(4*C*S.e) := by
  have ha : P.retune f S.e (p*T) ≠ 0 := retune_ne (mul_ne_zero h.nonzero (h.sublevel hl).1)
  have hh := (abs_le.mp (h.bounded_cost hl hw)).2
  exact relative_amp h.tiny.eps h.constant ha (by linarith only [hh,h.budget])
    h.tail h.relative h.matched

theorem locate (hl : loss S.η T ≤ ↑A)
    (hw : (|A|+1+W+2)*tol ≤ μ) :
    ∃ a, P.Mark δ S.e (costReal S.e (P.amp δ S.e χ)) a ∧
      |P.pivot δ S.e a - P.pivot δ S.e P.b - S.α^2*(-S.η*Real.log |T| - H)| ≤
        (M+3)*tol*S.α^2 := by
  have hc := (h.correct hl hw).2.2
  have hd := hc.trans (mul_le_of_le_one_right h.tiny.eps.le (by linarith only [h.relative]))
  have hh := h.bounded_cost hl hw
  have hy : |costReal S.e (P.amp δ S.e χ)| ≤ 3*μ := by
    rw [abs_le] at hd hh ⊢
    constructor <;> linarith only [hd.1,hd.2,hh.1,hh.2,h.toBracket.eps]
  obtain ⟨a,ha,_⟩ := h.root hy
  refine ⟨a,ha,?_⟩
  have hb := h.at_base.trans (mul_le_mul_of_nonneg_left h.spatial h.ramp.pos.le)
  have hp := h.phase (h.sublevel hl).1
  have he := hd.trans h.spatial
  rw [ha.2]
  rw [abs_le] at hb hp he ⊢
  constructor <;> linarith only [hb.1,hb.2,hp.1,hp.2,he.1,he.2]

end Reading

end Graded
end ReturnLaws
