module

public import Statement
public import Proofs.ExteriorDomain
public import Proofs.WindowSingle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Chronological decomposition and the regular sections on the two sides of a window -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

def EdgeSet (s t : ℝ) (ws : List (Window n)) := {x ∈ Icc s t | Outside ws x}

def Ordered (ws : List (Window n)) (s t : ℝ) :=
  s < t ∧ ws.Pairwise (fun W Z => W.b < Z.a) ∧ ∀ W ∈ ws, s < W.a ∧ W.a < W.b ∧ W.b < t

namespace Ordered
variable (h : Ordered (W::ws) s t)
include h

theorem cuts : s < W.a ∧ W.a < W.b ∧ W.b < t := h.2.2 W (.head _)
theorem after (hz : Z ∈ ws) : W.b < Z.a := (List.pairwise_cons.mp h.2.1).1 Z hz

theorem tail : Ordered ws W.b t :=
  ⟨h.cuts.2.2,(List.pairwise_cons.mp h.2.1).2,fun Z hz =>
    ⟨h.after hz,(h.2.2 Z (.tail _ hz)).2⟩⟩

theorem edges : EdgeSet s t (W::ws) = Icc s W.a ∪ EdgeSet W.b t ws := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    by_cases ha : x ≤ W.a
    · exact Or.inl ⟨hx.1,ha⟩
    have hb : W.b ≤ x := le_of_not_gt fun hb => he _ (.head _) ⟨lt_of_not_ge ha,hb⟩
    exact .inr ⟨⟨hb,hx.2⟩,fun _ hz => he _ (.tail _ hz)⟩
  rintro (hx|⟨hx,he⟩)
  · refine ⟨⟨hx.1,hx.2.trans (h.cuts.2.1.trans h.cuts.2.2).le⟩,?_⟩
    intro Z hz hu
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx.2.not_gt hu.1
    exact (hx.2.trans (h.cuts.2.1.trans (h.after hz)).le).not_gt hu.1
  refine ⟨⟨(h.cuts.1.trans h.cuts.2.1).le.trans hx.1,hx.2⟩,?_⟩
  intro Z hz hu
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hx.1.not_gt hu.2
  exact he Z hz hu

theorem take (hp : Exterior f s t (W::ws) p) :
    Section f s W.a p ∧ Exterior f W.b t ws p := by
  have hl : Icc s W.a ⊆ EdgeSet s t (W::ws) := by rw [h.edges]; exact subset_union_left
  have hr : EdgeSet W.b t ws ⊆ EdgeSet s t (W::ws) := by rw [h.edges]; exact subset_union_right
  exact ⟨⟨hp.1.mono hl,fun _ hx => hp.2 _ (hl hx)⟩,hp.1.mono hr,fun _ hx => hp.2 _ (hr hx)⟩

end Ordered

theorem exterior_nil : Exterior f s t [] p ↔ Section f s t p := by
  simp [Exterior,Section]
  intro _; rfl

theorem Ordered.start (h : Ordered ws s t) (hp : Exterior f s t ws p) : LineAt f p s :=
  (hp.2 s ⟨left_mem_Icc.mpr h.1.le,fun W hw he => (h.2.2 W hw).1.asymm he.1⟩).2

theorem Ordered.finish (h : Ordered ws s t) (hp : Exterior f s t ws p) : LineAt f p t :=
  (hp.2 t ⟨right_mem_Icc.mpr h.1.le,fun W hw he => (h.2.2 W hw).2.2.asymm he.2⟩).2

end Window
end ReturnLaws
