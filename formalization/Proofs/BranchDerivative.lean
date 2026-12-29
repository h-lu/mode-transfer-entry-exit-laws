module

public import Statement
public import Proofs.BranchAbove

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Simple roots off the negative real axis and the inverse branch -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def slope (d : Fin k → ℝ) (z : ℂ) := (base d).derivative.eval z

theorem strict (d : Fin k → ℝ) (z : ℂ) : HasStrictDerivAt (product d) (slope d z) z := by
  simpa only [eval_base] using! (base d).hasStrictDerivAt z

theorem sum_formula (hz : product d z ≠ 0) :
    slope d z = (∑ i, (z - d i)⁻¹) * product d z := by
  have hl := logDeriv_fun_prod (f := fun (i : Fin k) (u : ℂ) => u - d i) (s := Finset.univ)
    (x := z) (fun i _ => factor_ne hz i) (fun _ _ => by fun_prop)
  change logDeriv (product d) z = _ at hl
  rw [logDeriv_apply,(strict d z).hasDerivAt.deriv,div_eq_iff hz] at hl
  simpa [logDeriv_apply,one_div] using hl

theorem nonreal (hk : 0 < k) (hz : product d z ≠ 0) (hi : z.im ≠ 0) :
    slope d z ≠ 0 := by
  rw [sum_formula hz]
  refine mul_ne_zero (fun h => ?_) hz
  have hh := congrArg Complex.im h
  rw [Complex.im_sum,Complex.zero_im] at hh
  have hp (i : Fin k) : 0 < Complex.normSq (z-d i) :=
    Complex.normSq_pos.mpr (factor_ne hz i)
  have hn : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  rcases lt_or_gt_of_ne hi with he|he
  · exact (Finset.sum_pos (fun i _ => by
      rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact div_pos (neg_pos.mpr he) (hp i)) hn).ne' hh
  · exact (Finset.sum_neg (fun i _ => by
      rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos he) (hp i)) hn).ne hh

theorem slope_positive (hk : 0 < k) (d : Fin k → ℝ) (ha : 0 < a) :
    ∃ p : ℝ, 0 < p ∧ slope d (selected d a) = p := by
  obtain ⟨x,hx,he⟩ := above hk d ha
  refine ⟨(∑ i, (x-d i)⁻¹)*a, mul_pos (Finset.sum_pos
    (fun i _ => inv_pos.mpr (sub_pos.mpr (hx i))) ⟨⟨0,hk⟩,Finset.mem_univ _⟩) ha,?_⟩
  rw [eq_above hk ha hx he,sum_formula (he.trans_ne (Complex.ofReal_ne_zero.mpr ha.ne')),he]
  push_cast
  rfl

theorem slope_ne (hk : 0 < k) (d : Fin k → ℝ) (hg : g ∈ Complex.slitPlane) :
    slope d (selected d g) ≠ 0 := by
  by_cases hi : g.im = 0
  · have hr := (Complex.mem_slitPlane_iff.mp hg).resolve_right (not_not.mpr hi)
    obtain ⟨p,hp,he⟩ := slope_positive hk d hr
    rw [show (g.re:ℂ) = g from Complex.ext rfl hi.symm] at he
    exact he.trans_ne (Complex.ofReal_ne_zero.mpr hp.ne')
  have ht := (top hk d g).root
  apply nonreal hk (ht.trans_ne (Complex.slitPlane_ne_zero hg))
  intro h
  exact hi (ht ▸ product_real_im d h)

theorem inverse_deriv (hk : 0 < k) (d : Fin k → ℝ) (hg : g ∈ Complex.slitPlane) :
    HasDerivAt (selected d) (slope d (selected d g))⁻¹ g := by
  have ht := strict d (selected d g)
  have hn := slope_ne hk d hg
  have hd := (ht.to_localInverse hn).hasDerivAt
  rw [(top hk d g).root] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(continuous_slit hk d hg).eventually (ht.eventually_left_inverse hn)]
    with u hu
  rw [(top hk d u).root] at hu
  exact hu.symm

end Branch
end ReturnLaws
