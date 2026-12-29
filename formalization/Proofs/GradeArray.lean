module

public import Statement
public import Proofs.GradeTriangular
public import Proofs.LeaderTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Entrywise smoothness and limiting triangular matrices -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def array (g : ℕ) : (Fin g → Fin g → ℝ) →L[ℝ] Op g :=
  LinearMap.toContinuousLinearMap {
    toFun := op
    map_add' := fun f h => mat_injective (by ext; simp)
    map_smul' := fun c f => mat_injective (by ext; simp) }

theorem array_eq (A : Op g) : array g (fun i j => mat A i j) = A :=
  mat_injective (by change mat (op _) = mat A; ext; simp)

theorem array_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → Fin g → Fin g → ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => f x i j) p) :
    ContDiffAt ℝ ∞ (fun x => op (f x)) p :=
  (array g).contDiff.contDiffAt.comp p (f := f)
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i))

theorem norm_of_entries {A : Op g} (hr : 0 ≤ r) (h : ∀ i j, |mat A i j| ≤ r) :
    ‖A‖ ≤ ‖array g‖ * r := by
  have hp : ‖fun i j => mat A i j‖ ≤ r := by
    simp only [pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs]
    exact h
  exact (congrArg norm (array_eq A).symm).le.trans
    (((array g).le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))

theorem Short.diag_smooth (hs : G.Short k a b) : SmoothNear G.D₀ (Icc a b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd,_⟩ := hs.1
  exact hd

theorem Short.upper_smooth (hs : G.Short k a b) : SmoothNear G.U (Icc a b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hs.1
  exact hu

theorem upper_smooth (h : ContDiffAt ℝ ∞ G.U x) (r : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry G.upper) (r,x) := by
  unfold Function.uncurry upper
  apply array_smooth
  intro i j
  by_cases hij : G.level i < G.level j
  · simp only [ite_eq_left hij]
    exact (contDiffAt_fst.pow _).mul
      ((matrixEntry_smooth i j).contDiffAt.comp _ (h.comp (r,x) contDiffAt_snd))
  simp only [ite_eq_right hij]; exact contDiffAt_const

theorem Short.limiting_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (σ r : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (G.limiting σ)) (r,x) :=
by
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => G.D₀ z.2) (r,x) :=
    (hs.diag_smooth.at_point hx).comp (r,x) (f := Prod.snd) contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => σ) (r,x) := contDiffAt_const
  exact (hc.smul hd).add (Graded.upper_smooth (hs.upper_smooth.at_point hx) r)

end Graded
end ReturnLaws
