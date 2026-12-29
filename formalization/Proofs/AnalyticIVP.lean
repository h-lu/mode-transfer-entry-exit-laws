module

public import Statement
public import Proofs.IntegralOperator

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Parameter dependence of the evolution of continuous coefficients -/

namespace Volterra
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {a b : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {A : P → C(Icc a b,E →L[𝕜] E)} {z : P → E} {p : P} {n : ℕ∞ω}

def solve (s : Icc a b) (B : C(Icc a b,E →L[𝕜] E)) (v : E) (x : ℝ) :=
  response s B (ContinuousMap.const _ v) (projIcc a b (s.property.1.trans s.property.2) x)

theorem solve_eq (s : Icc a b) (B : C(Icc a b,E →L[𝕜] E)) (v : E)
    {x : ℝ} (hx : x ∈ Icc a b) :
    solve s B v x = v + ∫ t in (s:ℝ)..x, work s B (response s B (ContinuousMap.const _ v)) t := by
  unfold solve
  rw [projIcc_of_mem _ hx]
  exact response_eq s ⟨x,hx⟩ B (ContinuousMap.const _ v)

theorem solve_start (s : Icc a b) (B : C(Icc a b,E →L[𝕜] E)) (v : E) :
    solve s B v s = v := by rw [solve_eq _ _ _ s.property,intervalIntegral.integral_same,add_zero]

theorem solve_deriv (s : Icc a b) (B : C(Icc a b,E →L[𝕜] E)) (v : E)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (solve s B v) (B ⟨x,hx⟩ (solve s B v x)) (Icc a b) x := by
  let u := response s B (ContinuousMap.const _ v)
  have hw : work s B u x = B ⟨x,hx⟩ (solve s B v x) := by
    unfold work solve u
    rw [projIcc_of_mem _ hx]
  rw [← hw]
  exact ((primitive (work_cont s B u).continuousOn s.property hx).const_add v).congr
    (fun _ ht => solve_eq s B v ht) (solve_eq s B v hx)

theorem smooth (s : Icc a b) (x : ℝ) (hA : ContDiffAt 𝕜 n A p) (v : E) :
    ContDiffAt 𝕜 n (fun p => solve s (A p) v x) p := by
  let i : Icc a b := projIcc a b (s.property.1.trans s.property.2) x
  have hr : ContDiffAt 𝕜 n (fun p => response s (A p)) p :=
    ((response_analytic s (A p)).contDiffAt.comp p hA)
  have hv : ContDiffAt 𝕜 n (fun p => response s (A p) (ContinuousMap.const _ v)) p :=
    hr.clm_apply contDiffAt_const
  exact (ContinuousMap.evalCLM 𝕜 (M := E) i).contDiff.contDiffAt.comp p hv

end Volterra
end ReturnLaws
