module

public import Statement
public import Proofs.MassPrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integration of the nonlinear mass deficit, including the logarithmic case -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem variation_le {f g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ p q, HasDerivAt f p t ∧ HasDerivAt g q t ∧ |p| ≤ -q) :
    |f b-f a| ≤ g a-g b := by
  have h₁ : AntitoneOn (fun x => f x+g x) (Icc a b) := by
    apply anti_of_slope
    intro t ht
    obtain ⟨p,q,hp,hq,hle⟩ := hd t ht
    exact ⟨_,(hp.add hq).hasDerivWithinAt,by linarith only [(abs_le.mp hle).2]⟩
  have h₂ : MonotoneOn (fun x => f x-g x) (Icc a b) := by
    apply mono_of_slope
    intro t ht
    obtain ⟨p,q,hp,hq,hle⟩ := hd t ht
    exact ⟨_,(hp.sub hq).hasDerivWithinAt,by linarith only [(abs_le.mp hle).1]⟩
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hu := h₁ ha hb hab
  have hl := h₂ ha hb hab
  dsimp only at hu hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def potential (S : Shot s) (e d C K L B t : ℝ) :=
  S.expense C K * ((B+1)*S.length e d*S.stock e d t +
    S.branchFactor e d K L B*S.primitive (S.shifted e d t))

def variationCost (S : Shot s) (C K L B : ℝ) :=
  S.expense C K*(2*(B+1)+(S.innerCost K L B+1)*S.budget)

def tolerance (S : Shot s) (C K L B : ℝ) :=
  S.variationCost C K L B + S.front C K

namespace Band
variable (h : S.Band T e d C ξ K L B)
include h

theorem variation_pos : 0 < S.variationCost C K L B :=
  mul_pos h.toComparison.expense_pos (add_pos (mul_pos two_pos (add_pos h.cut.pos one_pos))
    (mul_pos (add_pos h.inner_pos one_pos) h.stage.budget_pos))

theorem tol_pos : 0 < S.tolerance C K L B := add_pos h.variation_pos h.front_pos

theorem integrate (hu : S.StopAt e d u) (hx : x ≤ u) (hw : |x| ≤ B*S.length e d) :
    let a := -(B*S.length e d)
    |S.stock e d x + S.mass e d x - (S.stock e d a + S.mass e d a)| ≤
       S.potential e d C K L B a - S.potential e d C K L B x := by
  refine variation_le (f := fun t => S.stock e d t + S.mass e d t)
    (g := S.potential e d C K L B) (abs_le.mp hw).1 ?_
  intro t ht
  have hl : |t| ≤ B*S.length e d := abs_le.mpr ⟨ht.1,ht.2.trans (abs_le.mp hw).2⟩
  have hy : t ∈ Icc (-S.T₁) u := ⟨(h.mem hl).1,ht.2.trans hx⟩
  have hv := h.toComparison.balance hu hy
  have hp := (h.shift_bounds hu hy).2.1
  have hd : HasDerivAt (S.shifted e d) (-S.loss e d t) t :=
    hv.stock.add_const _
  have hq := (h.stage.primitive_deriv hp).comp t hd
  have hd' := ((hv.stock.const_mul ((B+1)*S.length e d)).add
    (hq.const_mul (S.branchFactor e d K L B))).const_mul (S.expense C K)
  refine ⟨_,_,hv.stock.add hv.mass,hd',?_⟩
  rw [neg_add_eq_sub]
  have hz : |t|+e ≤ (B+1)*S.length e d := by linarith only [hl,h.scale.eps_le]
  have hi := add_le_add hz (h.projected hu hy.2 hl)
  exact hv.error.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi h.toComparison.expense_pos.le) hv.positive.le).trans_eq
      (by ring))

theorem potential_drop (hu : S.StopAt e d u)
    (hx : x ∈ Icc (-S.T₁) u) (hy : y ∈ Icc (-S.T₁) u) :
    S.potential e d C K L B x - S.potential e d C K L B y ≤
      S.variationCost C K L B * S.E e d := by
  have hl := h.scale.pos
  have hp := h.stage.primitive_cost hl (h.shift_bounds hu hy).1 (h.shift_bounds hu hx).2
  have hs : S.stock e d x-S.stock e d y ≤ 2 :=
    (sub_le_self _ (h.stock_range hu hy).1.le).trans (h.stock_range hu hx).2
  have hB := h.cut.pos
  have he := h.toComparison.expense_pos
  have hd := h.stage.budget_pos
  have hk := h.inner_pos
  have hb := h.branch_pos
  have hq : S.length e d^S.power * S.surcharge (S.length e d) ≤ S.E e d :=
    le_add_of_nonneg_left hl.le
  calc
    _ = S.expense C K * ((B+1)*S.length e d*(S.stock e d x-S.stock e d y) +
        S.branchFactor e d K L B*(S.primitive (S.shifted e d x)-S.primitive (S.shifted e d y))) :=
      by unfold potential; ring
    _ ≤ S.expense C K * ((B+1)*S.length e d*2 +
        S.branchFactor e d K L B*(S.budget*S.surcharge (S.length e d))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left hp hb.le)) he.le
    _ = S.expense C K * (2*(B+1)*S.length e d + (S.innerCost K L B+1)*S.budget*
      (S.length e d^S.power*S.surcharge (S.length e d))) := by unfold branchFactor; ring
    _ ≤ _ := by
      conv_rhs => rw [variationCost,mul_assoc,add_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h.scale.le_E (by positivity))
          (mul_le_mul_of_nonneg_left hq (by positivity))) he.le

theorem error (hu : S.StopAt e d u) (ht : t ≤ u) (hw : |t| ≤ B*S.length e d) :
    |S.stock e d t + S.mass e d t - 1| ≤ S.tolerance C K L B * S.E e d := by
  let a := -(B*S.length e d)
  have ha : a ∈ Icc (-S.T₁) u := ⟨neg_le_neg h.within.le,(abs_le.mp hw).1.trans ht⟩
  have hx : t ∈ Icc (-S.T₁) u := ⟨(h.mem hw).1,ht⟩
  have hb := (h.integrate hu ht hw).trans (h.potential_drop hu ha hx)
  have hc := (h.initial_error hu ha le_rfl).trans
    (mul_le_mul_of_nonneg_left (h.scale.eps_le.trans h.scale.le_E) h.front_pos.le)
  rw [tolerance,add_mul]
  exact (abs_sub_le _ (S.stock e d a + S.mass e d a) _).trans (add_le_add hb hc)

theorem accumulation : S.Accumulation e d B (S.tolerance C K L B) := by
  refine ⟨h.within,?_⟩
  intro t hw ht
  rw [sub_sub_eq_add_sub]
  rcases ht with ht|ht
  · exact h.error (.inl ht) le_rfl hw
  obtain ⟨u,hu⟩ := h.sample.cone.2.1
  have hl : t ≤ u := by
    rcases hu with hh|⟨rfl,_⟩
    · exact (ht.before h.stage (h.mem hw) hh).le
    exact (h.mem hw).2
  exact h.error hu hl hw

end Band
end Shot
end ReturnLaws
