module

public import Statement
public import Proofs.WindowRoute

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform lengths of all regular components for an ordered finite family -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {ws zs : List (Window n)} {Z : Window n} {q : ℝ → Line n} {u v d D L N : ℝ}

def Spaced (ws : List (Window n)) (δ s t : ℝ) :=
  δ ≤ t-s ∧ (∀ W ∈ ws, δ ≤ W.a-s ∧ δ ≤ t-W.b) ∧
  ∀ W ∈ ws, ∀ Z ∈ ws, W.b < Z.a → δ ≤ Z.a-W.b

theorem Spaced.tail (h : Spaced (W::ws) δ s t) (ho : Ordered (W::ws) s t) :
    Spaced ws δ W.b t :=
  ⟨(h.2.1 W (.head _)).2,fun Z hz =>
    ⟨h.2.2 W (.head _) Z (.tail _ hz) (ho.after hz),(h.2.1 Z (.tail _ hz)).2⟩,
    fun Y hy Z hz => h.2.2 Y (.tail _ hy) Z (.tail _ hz)⟩

theorem Arrangement.spaced (h : Arrangement f ws) :
    ∃ δ > 0, ∃ R > 0, ∀ s t, s < -R → R < t → Ordered ws s t ∧ Spaced ws δ s t := by
  have hd : Small fun δ => ∀ W ∈ ws, ∀ Z ∈ ws, W.b < Z.a → δ ≤ Z.a-W.b := by
    apply (eventually_all_finite ws.finite_toSet).mpr
    intro W _
    apply (eventually_all_finite ws.finite_toSet).mpr
    intro Z _
    by_cases hz : W.b < Z.a
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr hz))]
        with δ hδ _
      exact hδ
    exact Eventually.of_forall fun _ hy => (hz hy).elim
  obtain ⟨δ,hδ,hd⟩ := (ScaleLimit.pos.and hd).exists
  have hr : ∀ᶠ R in atTop, ∀ W ∈ ws, δ-W.a ≤ R ∧ W.b+δ ≤ R :=
    (eventually_all_finite ws.finite_toSet).mpr fun W _ =>
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop δ).and hr).exists
  refine ⟨δ,hδ,R,hδ.trans hR,?_⟩
  intro s t hs ht
  have hs' (W) (hw : W ∈ ws) : δ ≤ W.a-s ∧ δ ≤ t-W.b := by
    constructor <;> linarith only [hs,ht,(hr W hw).1,(hr W hw).2]
  refine ⟨⟨by linarith,h.1,fun W hw => ?_⟩,by linarith,hs',hd⟩
  exact ⟨sub_pos.mp (hδ.trans_le (hs' W hw).1),h.span hw,sub_pos.mp (hδ.trans_le (hs' W hw).2)⟩

theorem route_of_pieces (ho : Ordered ws s t) (hd : Spaced ws δ s t)
    (hc : ∀ W ∈ ws, Cross W f η C)
    (hr : ∀ x y, δ ≤ y-x → Icc x y ⊆ EdgeSet s t ws → Plain f η x y C) :
    Route f η C s t ws := by
  refine ⟨ho,?_⟩
  induction ws generalizing s with
  | nil =>
    exact hr _ _ hd.1 (fun x hx => ⟨hx,by simp [Outside]⟩)
  | cons W ws ih =>
    have he := ho.edges
    rw [he] at hr
    rw [Pieces]
    refine ⟨hr _ _ (hd.2.1 W (.head _)).1 subset_union_left,hc W (.head _),
      ih ho.tail (hd.tail ho) (fun Z hz => hc Z (.tail _ hz)) ?_⟩
    exact fun x y hl hs => hr x y hl (hs.trans subset_union_right)

end Window
end ReturnLaws
