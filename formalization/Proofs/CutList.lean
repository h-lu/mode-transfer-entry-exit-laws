module

public import Statement
public import Proofs.PassageRegular

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Consecutive regular intervals in the prescribed increasing list of cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}

def indices (m : ℕ) := List.ofFn (fun i : Fin m => i)

theorem indices_prod (T : Fin m → ℝ) : ((indices m).map T).prod = ∏ j, T j := by
  rw [indices,List.map_ofFn,List.prod_ofFn]
  rfl

inductive Itinerary (P : Passage n d m) (x : ℝ) : ℝ → List (Fin m) → Prop
  | last {s : ℝ} (lt : s < x) (regular : Icc s x ⊆ P.regularSet) : Itinerary P x s []
  | step {s : ℝ} {j : Fin m} {l : List (Fin m)} (lt : s < P.left j) (regular : Icc s (P.left j) ⊆ P.regularSet)
    (rest : Itinerary P x (P.right j) l) : Itinerary P x s (j::l)

namespace EntrySide
variable (h : P.EntrySide γ)
include h

theorem route (hx : x ∈ Icc P.u P.v)
    (hl : l.Pairwise (· < ·)) (hs : s ∈ Ico P.a P.u) (hw : ∀ j ∈ l, s < P.left j)
    (hc : ∀ j, P.right j ≤ s ∨ j ∈ l) : P.Itinerary x s l := by
  induction l generalizing s with
  | nil =>
    refine .last (hs.2.trans_le hx.1) ?_
    intro t ht
    exact ⟨⟨hs.1.trans ht.1,ht.2.trans hx.2⟩,fun j hj =>
      hj.2.not_ge (((hc j).resolve_right (List.not_mem_nil)).trans ht.1)⟩
  | cons j l ih =>
    obtain ⟨hp,hp'⟩ := List.pairwise_cons.mp hl
    have hj := h.cuts j
    refine .step (hw j (by simp)) ?_ (ih hp' ⟨(hj.1.trans hj.2.1).le,hj.2.2⟩
      (fun k hk => h.ordered (hp k hk)) ?_)
    · intro t ht
      refine ⟨⟨hs.1.trans ht.1,ht.2.trans (h.left j).1.2⟩,?_⟩
      intro k hk
      rcases hc k with hk'|hk'
      · exact hk.2.not_ge (hk'.trans ht.1)
      rcases List.mem_cons.mp hk' with rfl|hk'
      · exact hk.1.not_ge ht.2
      exact hk.1.not_ge (ht.2.trans (hj.2.1.trans (h.ordered (hp k hk'))).le)
    intro k
    rcases hc k with hk|hk
    · exact Or.inl (hk.trans ((hw j (by simp)).trans hj.2.1).le)
    rcases List.mem_cons.mp hk with rfl|hk
    · exact Or.inl le_rfl
    exact Or.inr hk

theorem itinerary (hx : x ∈ Icc P.u P.v) (hs : s ∈ Ico P.a P.u)
    (hw : ∀ j, s < P.left j) : P.Itinerary x s (indices m) :=
  h.route hx (List.pairwise_ofFn.mpr fun _ _ ht => ht) hs (fun j _ => hw j)
    (fun j => Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem complete (hx : x ∈ Icc P.u P.v) : P.Itinerary x P.a (indices m) :=
  h.itinerary hx ⟨le_rfl,h.au⟩ (fun j => (h.cuts j).1)

end EntrySide

theorem regular_compact (P : Passage n d m) : IsCompact P.regularSet := by
  have he : P.regularSet = Icc P.a P.v ∩ ⋂ k, (Ioo (P.left k) (P.right k))ᶜ := by
    ext x; simp [regularSet]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl)

theorem EntrySide.inner (h : P.EntrySide γ) (hs : Icc a b ⊆ P.regularSet)
    (ht : t ∈ Ioo a b) (j) : t ∉ Icc (P.left j) (P.right j) := by
  intro hj
  have hw : max a (P.left j) < min b (P.right j) := max_lt
    (lt_min (ht.1.trans ht.2) (ht.1.trans_le hj.2))
    (lt_min (hj.1.trans_lt ht.2) (h.cuts j).2.1)
  obtain ⟨x,hx,hx'⟩ := exists_between hw
  exact (hs ⟨(max_lt_iff.mp hx).1.le,(lt_min_iff.mp hx').1.le⟩).2 j
    ⟨(max_lt_iff.mp hx).2,(lt_min_iff.mp hx').2⟩

theorem Rate.regular (h : P.Rate e η) (hp : P.EntrySide γ)
    (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    (∫ t in a..b, P.rate e t) = ∫ t in a..b, P.lam t :=
  intervalIntegral.integral_congr_Ioo_of_le hab fun _ ht =>
    h.off _ (hs (Ioo_subset_Icc_self ht)).1 (hp.inner hs ht)

theorem Rate.regular_map (h : P.Rate e η) (hp : P.EntrySide γ)
    (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    P.V X δ e b a = normEvol (P.A X δ e) P.lam e b a := by
  rw [V,normEvol,normEvol,h.regular hp hab hs]

end Passage
end ReturnLaws
