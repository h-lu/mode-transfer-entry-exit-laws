module

public import Statement
public import Proofs.BranchRoots

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The upper selection at a tie of real parts -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem product_conj (d : Fin k → ℝ) (z : ℂ) : product d (conj z) = conj (product d z) := by
  simp [product,map_prod]

theorem product_real (d : Fin k → ℝ) (x : ℝ) :
    product d x = ↑(∏ j, (x - d j)) := by simp [product]

theorem product_real_im (d : Fin k → ℝ) (hz : z.im = 0) : (product d z).im = 0 := by
  rw [← Complex.conj_eq_iff_im,← product_conj,Complex.conj_eq_iff_im.mpr hz]

theorem norm_product (d : Fin k → ℝ) (z : ℂ) :
    ‖product d z‖ = ∏ i, ‖z-(d i:ℂ)‖ := by rw [product,norm_prod]

theorem norm_sq (z : ℂ) (x : ℝ) : ‖z-(x:ℂ)‖^2 = (z.re-x)^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [sq]

theorem factor_ne (hz : product d z ≠ 0) (i : Fin k) : z-(d i:ℂ) ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ _)

theorem norm_strict (hk : 0 < k) (hz : product d z ≠ 0)
    (hx : z.re = w.re) (hy : z.im^2 < w.im^2) : ‖product d z‖ < ‖product d w‖ := by
  rw [norm_product,norm_product]
  apply Finset.prod_lt_prod_of_nonempty₀ (fun i _ => norm_pos_iff.mpr (factor_ne hz i))
    _ ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  intro i _
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_sq,norm_sq,hx]
  gcongr

theorem tie (hk : 0 < k) (hg : g ≠ 0) (hz : product d z = g) (hw : product d w = g)
    (hx : z.re = w.re) : z = w ∨ z = conj w := by
  have hy : z.im^2 = w.im^2 := by
    rcases lt_trichotomy (z.im^2) (w.im^2) with ha|ha|ha
    · have hl := norm_strict hk (hz.trans_ne hg) hx ha
      simp [hz,hw] at hl
    · exact ha
    have hl := norm_strict hk (hw.trans_ne hg) hx.symm ha
    simp [hz,hw] at hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he|he
  · exact .inl (Complex.ext hx he)
  · exact .inr (Complex.ext hx he)

def Upper (d : Fin k → ℝ) (g z : ℂ) := Top d g z ∧ (g.im = 0 → 0 ≤ z.im)
def selected (d : Fin k → ℝ) (g : ℂ) := Classical.epsilon (Upper d g)

theorem selection (hk : 0 < k) (d : Fin k → ℝ) (g : ℂ) : Upper d g (selected d g) := by
  apply Classical.epsilon_spec
  obtain ⟨z,hz⟩ := exists_top hk d g
  by_cases hg : g.im = 0
  · rcases le_total 0 z.im with hi|hi
    · exact ⟨z,hz,fun _ => hi⟩
    exact ⟨conj z,⟨by rw [product_conj,hz.root,Complex.conj_eq_iff_im.mpr hg],hz.upper⟩,
      fun _ => neg_nonneg.mpr hi⟩
  exact ⟨z,hz,fun h => (hg h).elim⟩

theorem top (hk : 0 < k) (d : Fin k → ℝ) (g : ℂ) : Top d g (selected d g) :=
  (selection hk d g).1

theorem Top.tie (hz : Top d g z) (hw : Top d g w) (hk : 0 < k) (hg : g ≠ 0) :
    z = w ∨ z = conj w :=
  Branch.tie hk hg hz.root hw.root (le_antisymm (hw.upper z hz.root) (hz.upper w hw.root))

theorem Top.unique (hz : Top d g z) (hw : Top d g w) (hk : 0 < k) (hg : g.im ≠ 0) :
    z = w := by
  rcases hz.tie hw hk (fun h => hg (by rw [h]; rfl)) with h|h
  · exact h
  apply False.elim
  apply hg
  have ht := hz.root
  rw [h,product_conj,hw.root] at ht
  exact Complex.conj_eq_iff_im.mp ht

theorem Upper.unique (hz : Upper d g z) (hw : Upper d g w) (hk : 0 < k) (hg : g ≠ 0) :
    z = w := by
  by_cases hi : g.im = 0
  · rcases hz.1.tie hw.1 hk hg with h|h
    · exact h
    have hx := hz.2 hi
    rw [h,Complex.conj_im] at hx
    exact h.trans (Complex.conj_eq_iff_im.mpr (le_antisymm (neg_nonneg.mp hx) (hw.2 hi)))
  exact hz.1.unique hw.1 hk hi

end Branch
end ReturnLaws
