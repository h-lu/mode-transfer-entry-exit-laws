module

public import Statement
public import Proofs.GradeFlow
public import Proofs.WindowReconstruct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact conjugation of the current upper-group propagator -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Window
variable {J : ℕ}

def groupFlow (G : Graded n g q) (J : ℕ) (S : Scale q) :=
  flow (G.star J S.ξ S.e) S.e

theorem scaled_generator (G : Graded n g q) (J : ℕ) (ha : 0 < S.α) (x : ℝ) :
    let D := G.weights S.α
    let F := G.F J S S.e (S.t G.c x)
    D * (F - absc F • 1) = (1/S.α) • ((G.star J S.ξ S.e x - G.rate J S x • 1) * D) := by
  dsimp only
  rw [mul_sub,op_mul_smul,mul_one,G.rate_eq ha]
  change G.weights S.α * ((1/S.α) • ((G.weights S.α).inverse *
    (G.star J S.ξ S.e (S.x G.c (S.t G.c x)) - G.lc • 1) * G.weights S.α)) -
    G.f J S S.e (S.t G.c x) • G.weights S.α = _
  rw [x_t ha,op_mul_smul,← mul_assoc,← mul_assoc,(G.weights_valid ha).1,one_mul,
    sub_mul,op_smul_mul,one_mul,sub_mul,op_smul_mul,one_mul,op_add_smul,← sub_sub,
    ReturnLaws.op_smul_sub _ (_ - _),smul_smul,one_div,inv_mul_cancel_left₀ ha.ne']


theorem dilation_flow (G : Graded n g q) (he : 0 < S.e) (ha : 0 < S.α)
    (hc : ContinuousOn (G.star J S.ξ S.e) (Icc u v))
    (hf : ContinuousOn (G.F J S S.e) (Icc (S.t G.c u) (S.t G.c v)))
    (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) :
    G.groupFlow J S t s = G.weights S.α *
      flow (G.F J S S.e) S.η (S.t G.c t) (S.t G.c s) * (G.weights S.α).inverse := by
  let D := G.weights S.α
  let U := G.star J S.ξ S.e
  let F := G.F J S S.e
  let Y := fun x => G.groupFlow J S x s * D
  let Z := fun x => D * flow F S.η (S.t G.c x) (S.t G.c s)
  have h₁ := evolves_of_continuous hc S.e
  have h₂ := evolves_of_continuous hf S.η
  have hu := (absc_continuous G.dim_pos).comp_continuousOn hc
  have hv := (absc_continuous G.dim_pos).comp_continuousOn hf
  have hw : MapsTo (S.t G.c) (Icc u v) (Icc (S.t G.c u) (S.t G.c v)) :=
    fun _ hx => ⟨(t_mono ha G.c).monotone hx.1,(t_mono ha G.c).monotone hx.2⟩
  have hA : ContinuousOn (fun x => U x - absc (U x) • (1 : Op g)) (Icc u v) :=
    hc.sub (hu.smul continuousOn_const)
  suffices heq : Y t = Z t by
    change G.groupFlow J S t s = Z t * D.inverse
    rw [← heq]
    dsimp only [Y,D]
    rw [mul_assoc,(G.weights_valid ha).1,mul_one]
  refine matrix_unique (e := S.e) (Y := Y) (W := Z) hA hs ?_ ?_ ?_ ht
  · simp [Y,Z,groupFlow,flow,normEvol,h₁.self hs,h₂.self (hw hs),F]
  · intro x hx
    apply ((normEvol_forward h₁ hu hx hs).mul_const D).congr_deriv
    rw [op_smul_mul,mul_assoc]
    rfl
  intro x hx
  have hd : HasDerivAt (S.t G.c) (1/S.α) x :=
    ((hasDerivAt_id' x).sub_const G.c).div_const S.α
  have hh := (normEvol_forward h₂ hv (hw hx) (hw hs)).scomp x hd.hasDerivWithinAt hw
  apply (hh.const_mul D).congr_deriv
  have hη : (1/S.α) * (1/S.η) * (1/S.α) = 1/S.e := by unfold Scale.η; field_simp
  dsimp only [D,Function.comp_apply]
  rw [smul_smul,op_mul_smul,← mul_assoc,G.scaled_generator J ha,op_smul_mul,smul_smul,
    hη,mul_assoc]
  rfl

end Graded
end ReturnLaws
