module

public import Statement
public import Proofs.WindowRegular
public import Proofs.WindowIncident
public import Proofs.AbscissaBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Bounded complementary propagation through both turns -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov

theorem stable_strip {B : Param → ℝ → Op n} {μ : Param → ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, ContinuousAt
      (fun u : Site => B u.1 u.2 - μ u.1 u.2 • (1:Op n)) (0,x))
    (hf : ∀ x ∈ Icc a b, Below (B 0 x - μ 0 x • (1:Op n)) 0)
    (hc : ∀ᶠ q in approach, ContinuousOn (B q) (Icc a b) ∧ ContinuousOn (μ q) (Icc a b)) :
    ∃ C > 0, ∀ᶠ q in approach, OnPairs a b fun s t => ‖normEvol (B q) (μ q) q.2 t s‖ ≤ C := by
  let H := fun q t => B q t - μ q t • (1:Op n)
  have hh : ContinuousOn (H 0) (Icc a b) := by
    intro x hx
    exact ((hd x hx).comp (x := x) (f := fun t => (0,t))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨K,hK,r,hr,hk⟩ := local_frozen isCompact_Icc hh hf
  have hp := one_pos.trans_le hK
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((b-a)/r) (by norm_num : (1:ℝ)<2)
  refine ⟨(2*K)^(2^j:ℕ),by positivity,?_⟩
  filter_upwards [hc,step_limit.eventually hk,
    (strip_cont (A := H) hd (half_pos (tolerance_pos hp))).filter_mono approach_le]
    with q hq he hw
  have ha := evolves_of_continuous hq.1 q.2
  let V := normEvol (B q) (μ q) q.2
  have hs : OnPairs a b fun s t => t-s ≤ r → ‖V t s‖ ≤ 2*K := by
    intro s hs t ht hst
    apply (he.1 s hs s t).bounded ha hq.2 hs ht
    intro x hx
    have hx' := Icc_subset_Icc hs.1 ht.2 hx
    have hl := he.2 x hx' s hs (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_sub hx.2 le_rfl).trans hst)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (H 0 x) _).trans
    exact (add_le_add (hw x hx').le hl).trans_eq (add_halves _)
  have chain : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ y ∈ Icc s t, V t y * V y s = V t s :=
    fun _ hs _ ht _ hy => normEvol_chain ha hq.2 ⟨hs.1.trans ht.1,ht.2⟩
      (Icc_subset_Icc hs.1 ht.2 hy) hs
  intro s h₁ t h₂
  apply dyadic_map_bound (V := V) chain (by positivity : 0 ≤ 2*K) hs j s h₁ t h₂
  exact (sub_le_sub h₂.2 h₁.1).trans ((div_lt_iff₀ hr).mp hj).le

namespace Family
variable (h : W.Family F)
include h

theorem local_strip : ∀ᶠ q in approach, ∀ t ∈ Icc W.a W.b, W.LocalData F (q,t) :=
  (isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht =>
    h.local_data ht).filter_mono approach_le

theorem rest_bound : ∃ C > 0, ∀ᶠ q in approach, OnPairs W.a W.b fun s t =>
    ‖normEvol (W.rest (F q.1) q.2) (absc ∘ F q.1) q.2 t s‖ ≤ C := by
  apply stable_strip (B := fun q => W.rest (F q.1) q.2) (μ := fun q => absc ∘ F q.1)
  · intro x hx
    have ha := (absc_continuous (by have := h.rank; omega : 0 < n)).continuousAt.comp
      (f := fun u : Site => F u.1.1 u.2) (x := (0,x))
      ((h.smooth x hx).self_of_nhds.continuousAt.comp (x := ((0:Param),x)) (f := fun u : Site => (u.1.1,u.2))
        (continuousAt_fst.fst.prodMk continuousAt_snd))
    exact (h.local_data hx).self_of_nhds.lower.continuousAt.sub (ha.smul continuousAt_const)
  · intro x hx
    simp only [rest,Prod.fst_zero,Prod.snd_zero,Function.comp_apply,blocks_zero]
    exact split_lower (h.frame hx).self_of_nhds.1.split
  filter_upwards [h.local_strip,h.intervals] with q hu hi
  refine ⟨fun x hx => ?_,hi.rate⟩
  exact ((hu x hx).lower.continuousAt.comp (x := x) (f := fun t => (q,t))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end Family

end Window
end ReturnLaws
