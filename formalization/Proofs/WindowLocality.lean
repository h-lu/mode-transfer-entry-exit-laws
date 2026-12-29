module

public import Statement
public import Proofs.WindowGerm
public import Proofs.WindowOrdered

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Using exact homogeneity on the scaled interval, including both cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {g : ℝ → Op n}

theorem exterior_eqOn {ws : List (Window n)} (hp : Exterior f s t ws p)
    (he : EqOn f g (Icc s t)) : Exterior g s t ws p := by
  refine ⟨hp.1,fun x hx => ?_⟩
  rw [← he hx.1]
  exact hp.2 x hx

theorem conversion_eqOn (he : EqOn f g (Icc s t)) (ha : s < W.a) (hab : W.a < W.b)
    (hb : W.b < t) (e : ℝ) (p : ℝ → Line n) :
    W.phase f e = W.phase g e ∧ W.convert f e p = W.convert g e p := by
  have hq (x) (hx : x ∈ Icc W.a W.b) := W.Q_germ
    (show f =ᶠ[𝓝 x] g from Filter.Eventually.mono (Icc_mem_nhds (ha.trans_le hx.1)
      (hx.2.trans_lt hb) : ∀ᶠ y in 𝓝 x, y ∈ Icc s t) fun _ hy => he hy) e
  have hp : W.H f e = W.H g e := by
    unfold H
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro x hx
    have hu := he (show x ∈ Icc s t from ⟨(ha.trans_le hx.1).le,(hx.2.trans_lt hb).le⟩)
    simp only [positiveRoot,(hq x hx).1,(hq x hx).2,hu]
  constructor
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro x hx
    simp only [(hq x hx).2]
  simp only [convert,hp,(hq _ (left_mem_Icc.mpr hab.le)).2,(hq _ (right_mem_Icc.mpr hab.le)).2]

end Window
end ReturnLaws
