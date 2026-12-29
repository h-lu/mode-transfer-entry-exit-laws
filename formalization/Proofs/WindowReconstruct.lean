module

public import Statement
public import Proofs.WindowPerturb

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Restoring the third-order changes of coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def flow (f : ℝ → Op n) (η : ℝ) := normEvol f (absc ∘ f) η

namespace Regular
variable (h : W.Regular f η)
include h

theorem continuous : ContinuousOn f (Icc W.a W.b) :=
  fun _ hx => (h.sites _ hx).current.continuousAt.continuousWithinAt

theorem equation (hx : x ∈ Icc W.a W.b) :
    η • deriv (W.frame3 f η) x + W.frame3 f η x * W.raw f η x =
      f x * W.frame3 f η x + (0:ℝ) • W.frame3 f η x := by
  have hi := (h.inverse x hx).1
  unfold raw Reduction.full moved frame3
  unfold frame3 at hi
  rw [← mul_assoc,hi,one_mul,op_zero_smul,add_zero,add_sub_cancel]

theorem restore (hs : s ∈ Icc W.a W.b) (ht : t ∈ Icc W.a W.b) :
    flow f η t s = W.frame3 f η t * W.rawFlow f η t s * (W.frame3 f η s).inverse := by
  have he := change_flow (S := W.frame3 f η) (γ := fun _ => 0) h.pos
    (evolves_of_continuous h.actual η) (evolves_of_continuous h.continuous η)
    h.continuous h.rate continuousOn_const
    (fun x hx => (h.frame x hx).differentiableAt (by simp)) (fun _ hx => h.equation hx) hs ht
  simp only [sub_zero] at he
  rw [rawFlow,he,mul_assoc,(h.inverse s hs).1,mul_one]
  rfl

end Regular

structure Near (A B : Op n) (η M : ℝ) : Prop where
  now : ‖A‖ ≤ M
  base : ‖B‖ ≤ M
  diff : ‖A-B‖ ≤ M*η

theorem near_strip {T : Param → ℝ → Op n}
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry T) (0,t)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ q in approach, ∀ x ∈ Icc a b, Near (T q x) (T (frozen q) x) q.2 M := by
  filter_upwards [strip_sup (A := T) (a := a) (b := b) (fun _ ht => (hd _ ht).continuousAt),
    freeze_error hd] with M hm hd
  filter_upwards [hm.filter_mono approach_le,(frozen_limit.mono_left approach_le).eventually hm,
    hd.filter_mono approach_le,step_pos] with q hn hb hu he x hx
  exact ⟨hn x hx,hb x hx,by simpa only [abs_of_pos he] using hu x hx⟩

theorem Family.bases (h : W.Family F) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ q in approach, ∀ x ∈ Icc W.a W.b,
      Near (W.frame3 (F q.1) q.2 x) (W.basis (F q.1) x) q.2 M ∧
      Near (W.frame3 (F q.1) q.2 x).inverse (W.basis (F q.1) x).inverse q.2 M := by
  let T := fun q : Param => W.frame3 (F q.1) q.2
  have ha := near_strip (T := T) (a := W.a) (b := W.b)
    (fun _ hx => (h.local_data hx).self_of_nhds.frame)
  have hb := near_strip (T := fun q x => (T q x).inverse) (a := W.a) (b := W.b)
    (fun _ hx => (h.local_data hx).self_of_nhds.inverse)
  filter_upwards [ha,hb] with M hm hk
  filter_upwards [hm,hk] with q hu hv x hx
  simpa only [T,frozen,frame3_zero] using And.intro (hu x hx) (hv x hx)

theorem Family.flow_bound (h : W.Family F) : ∃ C > 0, ∀ᶠ q in approach,
    Cap (flow (F q.1) q.2) q.2 W.a W.b C := by
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and h.bases).exists
  obtain ⟨M,hM,hm⟩ := h.perturbation
  obtain ⟨C,hC,hc⟩ := h.block_bound
  refine ⟨K*(M+C)*K,by positivity,?_⟩
  filter_upwards [h.regular,hm,hc,hk,step_small] with q hi hr hv hb hu s hs t ht
  have ht' : t ∈ Icc W.a W.b := ⟨hs.1.trans ht.1,ht.2⟩
  have hw := hv.extend hi.pos hu hM hr
  rw [hi.restore hs ht']
  exact (triple (hb t ht').1.now (hw s hs t ht) (hb s hs).2.now).trans_eq (by ring)

end Window
end ReturnLaws
