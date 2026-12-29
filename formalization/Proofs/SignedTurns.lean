module

public import Statement
public import Proofs.SignedObservation
public import Proofs.DuoDouble
public import Proofs.BranchScaling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Homogeneous dilation detects transversality at a double root -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

theorem circle_cd (G : Graded n k 0) (m : ℕ) : ContDiff ℝ ∞ (G.circle m) :=
  ((contDiff_id.smul contDiff_const).add contDiff_const).add contDiff_const

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem ray (t : ℝ) (hi : (G.leading m t).im = 0) (u : ℝ) :
    (cp (G.circle m (u*t))).eval (↑(u * (G.leading m t).re)) =
      (u:ℂ)^k * (G.corner m:ℂ) - G.corner m := by
  rw [hc.polynomial,Complex.ofReal_mul,show (↑(G.leading m t).re : ℂ) = G.leading m t from Complex.ext rfl (by simpa using hi.symm)]
  congr 1
  change product (Branch.line G.slopes (u*t)) ((u:ℂ)*G.leading m t) = _
  rw [product_scale]
  exact congrArg ((u:ℂ)^k * ·) (hc.rightmost_sel t).1.2.1

theorem transverse (ht : Duo.Twin (G.circle m t) (G.leading m t)) (hi : (G.leading m t).im = 0) :
    deriv (fun u => PairCuts.discriminant (G.circle m u)) t ≠ 0 := by
  obtain ⟨T,hT,_⟩ := ht.real_split hc.length (hc.observes t)
  let Q := fun u => PairCuts.discriminant (G.circle m u)
  have hq : ContDiffAt ℝ ∞ Q t :=
    (Duo.cd_disc hT).comp t (G.circle_cd m).contDiffAt
  intro hd
  have hz : HasDerivAt Q 0 t := hd ▸ (hq.differentiableAt (by simp)).hasDerivAt
  have hu : HasDerivAt (fun u => Q (u*t)) 0 1 := by
    have hw : HasDerivAt Q 0 (1*t) := by simpa only [one_mul] using hz
    simpa only [Function.comp_def,id_eq,zero_mul,mul_zero] using
      hw.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const t)
  let F := fun u => G.circle m (u*t)
  let X := fun u : ℝ => u * (G.leading m t).re
  have hf : ContDiff ℝ ∞ F := (G.circle_cd m).comp (contDiff_id.mul contDiff_const)
  have hv : ContDiff ℝ ∞ X := contDiff_id.mul contDiff_const
  have he : F 1 = G.circle m t := by simp [F]
  have h₀ := Duo.double_zero (F := F) (X := X) (z := G.leading m t) (p := coordinate G.lo)
    (t := 1) hf.contDiffAt hv.contDiffAt (by rw [he]; exact ht)
    hc.length (by rw [he]; exact hc.observes t) hi (one_mul _) hu
  have h₁ : HasDerivAt (fun u : ℝ => (u:ℂ)^k * (G.corner m:ℂ) - G.corner m)
      ((k:ℂ) * (G.corner m:ℂ)) 1 := by
    simpa using ((((hasDerivAt_id' (1:ℝ)).ofReal_comp.pow k).mul_const
      (G.corner m:ℂ)).sub_const (G.corner m:ℂ))
  have h₂ := h₀.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall (hc.ray t hi)))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr G.dim_pos.ne')
    (Complex.ofReal_ne_zero.mpr hc.corner_ne) h₂.symm

end Chain

end Graded
end ReturnLaws
