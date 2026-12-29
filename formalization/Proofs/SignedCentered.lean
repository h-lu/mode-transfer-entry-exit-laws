module

public import Statement
public import Proofs.SignedBranch
public import Proofs.BranchTranslate
public import Proofs.BranchWhole

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Centering the extreme slopes in the two signed integrals -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

def profile (G : Graded n k 0) (i : Fin k) (σ : ℝ) (j : Fin k) :=
  σ * (G.slopes j - G.slopes i)

def deviation (G : Graded n k 0) (x t : ℝ) :=
  selected (Branch.line G.slopes t) x - (G.envelope t : ℂ)

theorem quad_eq (G : Graded n k 0) (i : Fin k) (σ : ℝ) :
    G.quad i σ = Branch.density (G.profile i σ) := by
  ext y
  unfold quad Branch.density profile slopes
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem peak_before : Peak (G.profile G.lo (-1)) G.lo := by
  refine ⟨by simp [profile],fun j hj => ?_⟩
  have hv : G.slopes G.lo < G.slopes j := hc.strict ((hc.first j).lt_of_ne (Ne.symm hj))
  rw [profile,neg_one_mul]
  exact neg_neg_of_pos (sub_pos.mpr hv)

theorem peak_after : Peak (G.profile G.hi 1) G.hi := by
  refine ⟨by simp [profile],fun j hj => ?_⟩
  rw [profile,one_mul]
  exact sub_neg.mpr (hc.strict ((hc.last j).lt_of_ne hj))

theorem extreme : G.slopes G.lo ≤ G.slopes G.hi :=
  hc.strict.monotone (hc.first G.hi)

theorem dev_integral (hx : x ≠ 0) :
    Integrable (G.deviation x) ∧ (∫ t, G.deviation x t) =
      action (G.profile G.lo (-1)) x + action (G.profile G.hi 1) x := by
  have hn := Complex.ofReal_ne_zero.mpr hx
  apply halves hc.length hc.peak_before hc.peak_after hn le_rfl
  · intro t ht
    apply translate G.dim_pos hn
    intro j
    have hv : G.envelope (-t) = -t * G.slopes G.lo :=
      max_eq_left (mul_le_mul_of_nonpos_left hc.extreme (neg_nonpos.mpr ht.le))
    rw [Branch.line,Branch.line,hv,profile]
    ring
  · intro t ht
    apply translate G.dim_pos hn
    intro j
    have hv : G.envelope t = t * G.slopes G.hi :=
      max_eq_right (mul_le_mul_of_nonneg_left hc.extreme ht.le)
    rw [Branch.line,Branch.line,hv,profile]
    ring

theorem positive_dev : G.deviation |G.corner m| =
    fun t => (↑(G.positive m t - G.envelope t : ℝ) : ℂ) := by
  funext t
  rw [deviation,Complex.ofReal_sub,hc.positive_sel]

theorem principal_dev : G.deviation (G.corner m) =
    fun t => G.leading m t - ↑(G.envelope t) := by
  funext t
  rw [deviation,hc.leading_sel]
end Chain

end Graded
end ReturnLaws
