module

public import Statement
public import Proofs.BranchContinuity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Real root above every diagonal entry and its strict dominance -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem index_max (hk : 0 < k) (d : Fin k → ℝ) :
    ∃ i, ∀ j, d j ≤ d i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ j)⟩

theorem above (hk : 0 < k) (d : Fin k → ℝ) (ha : 0 < a) :
    ∃ x : ℝ, (∀ j, d j < x) ∧ product d x = a := by
  obtain ⟨i,hi⟩ := index_max hk d
  let F (x : ℝ) := ∏ j, (x-d j)
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F (d i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have he : a ≤ F (d i+(a+1)) := by
    calc
      a ≤ (a+1)^k := (lt_add_one a).le.trans (le_self_pow₀ (by linarith) hk.ne')
      _ = ∏ _j : Fin k, (a+1) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by linarith [hi j]
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc (show d i ≤ d i+(a+1) by linarith)
    hc.continuousOn (show a ∈ Icc (F (d i)) (F (d i+(a+1))) from ⟨h0.le.trans ha.le,he⟩)
  have ht : d i < x := hx.1.lt_of_ne (fun h => ha.ne (h0.symm.trans (h ▸ hf : F (d i) = a)))
  exact ⟨x,fun j => (hi j).trans_lt ht,(product_real d x).trans (congrArg Complex.ofReal hf)⟩

theorem above_top (hk : 0 < k) (hx : ∀ j, d j < x) : Top d (product d x) x := by
  refine ⟨rfl,?_⟩
  intro w hw
  by_contra! hn
  change x < w.re at hn
  refine (ne_of_lt (show ‖product d x‖ < ‖product d w‖ from ?_)) (congrArg norm hw.symm)
  rw [norm_product,norm_product]
  have hf (i : Fin k) : ‖(x:ℂ)-d i‖ = x - d i := by
    rw [← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr (hx i).le)]
  apply Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => (sub_pos.mpr (hx i)).trans_eq (hf i).symm) _ ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  intro i _
  rw [hf]
  exact (sub_lt_sub_right hn _).trans_le (Complex.re_le_norm (w-d i))

theorem eq_above (hk : 0 < k) (ha : 0 < a) (hx : ∀ j, d j < x) (he : product d x = a) :
    selected d a = x := by
  have ht := above_top hk hx
  rw [he] at ht
  rcases (top hk d a).tie ht hk (Complex.ofReal_ne_zero.mpr ha.ne') with h|h
  · exact h
  · simpa using h

theorem positive (hk : 0 < k) (d : Fin k → ℝ) (ha : 0 < a) :
    (∀ j, d j < (selected d a).re) ∧ (selected d a).im = 0 := by
  obtain ⟨x,hx,he⟩ := above hk d ha
  rw [eq_above hk ha hx he]
  exact ⟨hx,rfl⟩

theorem unique_slit (hk : 0 < k) (hg : g ∈ Complex.slitPlane) (hz : Top d g z) :
    z = selected d g := by
  by_cases hi : g.im = 0
  · have hr := (Complex.mem_slitPlane_iff.mp hg).resolve_right (not_not.mpr hi)
    have hc : (g.re:ℂ) = g := Complex.ext rfl hi.symm
    have he := (positive hk d hr).2
    rw [hc] at he
    rcases hz.tie (top hk d g) hk (Complex.slitPlane_ne_zero hg) with h|h
    · exact h
    · exact h.trans (Complex.conj_eq_iff_im.mpr he)
  exact hz.unique (top hk d g) hk hi

theorem continuous_slit (hk : 0 < k) (d : Fin k → ℝ) (hg : g ∈ Complex.slitPlane) :
    ContinuousAt (selected d) g :=
  convergence hk tendsto_const_nhds tendsto_id
    (Eventually.of_forall (top hk d)) (fun _ hz _ => unique_slit hk hg hz)

end Branch
end ReturnLaws
