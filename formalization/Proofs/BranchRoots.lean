module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Rightmost roots for a product of real linear factors -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def product (d : Fin k → ℝ) (z : ℂ) := ∏ i, (z - d i)

def base (d : Fin k → ℝ) : ℂ[X] := ∏ i, (X - C (d i : ℂ))
def equation (d : Fin k → ℝ) (g : ℂ) := base d - C g

theorem eval_base (d : Fin k → ℝ) (z : ℂ) : (base d).eval z = product d z := by
  simp [base,eval_prod,product]

theorem eval_equation (d : Fin k → ℝ) (g z : ℂ) :
    (equation d g).eval z = product d z - g := by simp [equation,eval_base]

theorem monic_base (d : Fin k → ℝ) : (base d).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem degree_base (d : Fin k → ℝ) : (base d).natDegree = k := by
  rw [base,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem degree_pos (hk : 0 < k) (d : Fin k → ℝ) : 0 < (base d).degree := by
  rw [degree_eq_natDegree (monic_base d).ne_zero,degree_base]
  exact_mod_cast hk

theorem monic (hk : 0 < k) (d : Fin k → ℝ) (g : ℂ) : (equation d g).Monic :=
  (monic_base d).sub_of_left (degree_C_le.trans_lt (degree_pos hk d))

theorem roots_card (d : Fin k → ℝ) (g : ℂ) :
    (equation d g).roots.card = k := by
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits _),equation,natDegree_sub_C,degree_base]

theorem root_iff (hk : 0 < k) : z ∈ (equation d g).roots ↔ product d z = g := by
  rw [mem_roots (monic hk d g).ne_zero,IsRoot,eval_equation,sub_eq_zero]

theorem distance (hk : 0 < k) (hr : 0 < r) (he : ‖product d z - g‖ < r^k) :
    ∃ w, product d w = g ∧ ‖z-w‖ < r := by
  by_contra! hn
  apply he.not_ge
  rw [← eval_equation,(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (monic hk d g)]
  have hw : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod :=
    fun s => map_multiset_prod (normHom : ℂ →*₀ ℝ) s
  rw [hw,Multiset.map_map]
  have hb := Multiset.prod_map_le_prod_map₀ (s := (equation d g).roots)
    (fun _ => r) (fun w => ‖z-w‖) (fun _ _ => hr.le)
    (fun w hw => hn w ((root_iff hk).mp hw))
  rw [Multiset.map_const',Multiset.prod_replicate,roots_card] at hb
  exact hb

structure Top (d : Fin k → ℝ) (g z : ℂ) : Prop where
  root : product d z = g
  upper : ∀ w, product d w = g → w.re ≤ z.re

theorem exists_top (hk : 0 < k) (d : Fin k → ℝ) (g : ℂ) :
    ∃ z, Top d g z := by
  have hh : 0 < (equation d g).roots.card := by rwa [roots_card]
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp hh
  obtain ⟨w,hw,he⟩ := (equation d g).roots.finite_toSet.isCompact.exists_isMaxOn
    (f := Complex.re) ⟨z,hz⟩ Complex.continuous_re.continuousOn
  exact ⟨w,(root_iff hk).mp hw,fun _ hu => he ((root_iff hk).mpr hu)⟩

end Branch
end ReturnLaws
