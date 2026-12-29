module

public import Statement
public import Proofs.BranchSelection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Real translations preserve the upper principal root -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem translated (he : ∀ j, d j = f j - x) (z : ℂ) : product d (z-x) = product f z := by
  unfold product
  apply Finset.prod_congr rfl
  intro i _
  rw [he,Complex.ofReal_sub]
  ring

theorem translate (hk : 0 < k) (hg : g ≠ 0) (he : ∀ j, d j = f j - x) :
    selected f g - x = selected d g := by
  have hz := selection hk f g
  apply Upper.unique _ (selection hk d g) hk hg
  refine ⟨⟨by rw [translated he,hz.1.root],?_⟩,fun hi => by simpa using hz.2 hi⟩
  intro w hw
  have hv : product f (w+x) = g := by rw [← translated he,add_sub_cancel_right,hw]
  have hu := hz.1.upper _ hv
  rw [Complex.add_re,Complex.ofReal_re] at hu
  rw [Complex.sub_re,Complex.ofReal_re]
  exact le_sub_iff_add_le.mpr hu

end Branch
end ReturnLaws
