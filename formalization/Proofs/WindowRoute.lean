module

public import Statement
public import Proofs.WindowOrdered

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth exterior choices on disjoint regular pieces and readiness at each cut -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

theorem Ordered.join (h : Ordered (W::ws) s t) (hp : Section f s W.a p)
    (hq : Exterior f W.b t ws q) : ∃ z, Exterior f s t (W::ws) z := by
  obtain ⟨m,hl,hr⟩ := exists_between h.cuts.2.1
  let z := fun x => if x < m then p x else q x
  have hs : SmoothNear (pair z) (EdgeSet s t (W::ws)) := by
    apply SmoothNear.of_eventually
    rw [h.edges]
    rintro x (hx|hx)
    · filter_upwards [hp.1.eventually hx,gt_mem_nhds (hx.2.trans_lt hl)] with y hy hm
      apply hy.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hm] with u hu
      simp only [pair,z,ite_eq_left hu]
    filter_upwards [hq.1.eventually hx,lt_mem_nhds (hr.trans_le hx.1.1)] with y hy hm
    apply hy.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hm] with u hu
    simp only [pair,z,ite_eq_right (not_lt.mpr hu.le)]
  refine ⟨z,hs,?_⟩
  intro x hx
  change x ∈ EdgeSet s t (W::ws) at hx
  rw [h.edges] at hx
  rcases hx with hx|hx
  · simpa only [z,ite_eq_left (hx.2.trans_lt hl)] using hp.2 x hx
  simpa only [z,ite_eq_right (hr.trans_le hx.1.1).not_gt] using hq.2 x hx

def Pieces (f : ℝ → Op n) (η C t : ℝ) : List (Window n) → ℝ → Prop
  | [], s => Plain f η s t C
  | W :: ws, s => Plain f η s W.a C ∧ W.Cross f η C ∧ Pieces f η C t ws W.b

structure Route (f : ℝ → Op n) (η C s t : ℝ) (ws : List (Window n)) : Prop where
  order : Ordered ws s t
  pieces : Pieces f η C t ws s

theorem Route.head (h : Route f η C s t (W::ws)) : Plain f η s W.a C :=
  (show _ ∧ _ from h.pieces).1
theorem Route.window (h : Route f η C s t (W::ws)) : W.Cross f η C :=
  (show _ ∧ _ ∧ _ from h.pieces).2.1
theorem Route.tail (h : Route f η C s t (W::ws)) : Route f η C W.b t ws :=
  ⟨h.order.tail,(show _ ∧ _ ∧ _ from h.pieces).2.2⟩
theorem Route.last (h : Route f η C s t []) : Plain f η s t C := h.pieces

theorem Route.choice (h : Route f η C s t ws) : ∃ p, Exterior f s t ws p := by
  induction ws generalizing s with
  | nil => simpa only [exterior_nil] using h.last.choice
  | cons W ws ih =>
    obtain ⟨p,hp⟩ := h.head.choice
    obtain ⟨q,hq⟩ := ih h.tail
    exact h.order.join hp hq

theorem Route.cuts (h : Route f η C s t (W::ws)) (hp : Exterior f s t (W::ws) p) :
    LineAt f p W.a ∧ LineAt f p W.b :=
  ⟨(h.order.take hp).1.unit (right_mem_Icc.mpr h.order.cuts.1.le),
    h.order.tail.start (h.order.take hp).2⟩

theorem Route.ready (h : Route f η C s t ws) (hp : Exterior f s t ws p) :
    Ready f η s t ws p := by
  induction ws generalizing s with
  | nil => exact ⟨hp,by simp⟩
  | cons W ws ih =>
    refine ⟨hp,?_⟩
    intro Z hz
    have hv := h.order.2.2 Z hz
    refine ⟨hv.1,hv.2.2,?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨h.window.valid,h.window.cuts p (h.cuts hp).1 (h.cuts hp).2⟩
    exact ((ih h.tail (h.order.take hp).2).2 Z hz).2.2

end Window
end ReturnLaws
