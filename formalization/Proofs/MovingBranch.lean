module

public import Statement
public import Proofs.ReturnCompact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Motion of the quadratic bend along the actual terminal phase -/

set_option synthInstance.maxHeartbeats 180000
namespace Tracking
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {M L : ℝ}

variable {I : Set ℝ} {A : ℝ → E} {v : E} {g : E × ℝ → F} {p : ℝ → ℝ}
    {t e c l z : ℝ}

theorem along (he : 0 < e) (hg : DifferentiableAt ℝ g (A t,p t))
    (ha : HasDerivWithinAt A v I t)
    (hz : HasDerivWithinAt p (p t*((l+e*c)/e)) I t) :
    HasDerivWithinAt (fun s => g (A s,p s)) ((1/e) •
      ((l*p t) • deriv (fun u => g (A t,u)) (p t) +
        e • fderiv ℝ g (A t,p t) (v,c*p t))) I t := by
  have hh := hg.hasFDerivAt.comp_hasDerivAt (p t) (f := fun u => (A t,u))
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hm : (v,p t*((l+e*c)/e)) = (1/e) • ((l*p t) • ((0:E),(1:ℝ)) + e • (v,c*p t)) := by
    ext
    · simp [one_div,inv_smul_smul₀ he.ne']
    · simp only [Prod.smul_snd,Prod.snd_add,smul_eq_mul]
      field_simp
  apply (hg.hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk hz)).congr_deriv
  rw [hm,map_smul,map_add,map_smul,map_smul,
    show deriv (fun u => g (A t,u)) (p t) = _ from hh.deriv]

theorem quadratic {a : E} (hg : DifferentiableAt ℝ g (a,z)) :
    fderiv ℝ (fun w : E × ℝ => w.2^2 • g w) (a,z) (v,c*z) =
      z^2 • (fderiv ℝ g (a,z) (v,c*z) + (2*c) • g (a,z)) := by
  have hh := (((hasFDerivAt_snd (𝕜 := ℝ) (p := (a,z))).pow 2).smul hg.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun w : E × ℝ => w.2^2 • g w) (a,z) = _ from hh]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    two_smul,show 2-1 = (1:ℕ) from rfl,pow_one,smul_eq_mul]
  module

end Tracking

namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {a₀ : Launch q n d} {u : Launch q n d × ℝ} {v : Vec n}

theorem bend_cd (h : R.Regular u) : ContDiffAt ℝ ∞ R.bend u :=
  (contDiffAt_snd.pow 2).smul h.valid.1

theorem bend_velocity (hi : i ∈ K) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v) (hu : R.Regular (axis D i x,z)) :
    let P := D i
    let a := axis D i x
    (P.lam x*z) • deriv (fun u => R.bend (a,u)) z =
      P.F x P.w₀ (R.beam (a,z)) 0 - P.A₀ x (z • P.r x) := by
  let a := axis D i x
  let P := D i
  have ht : DifferentiableAt ℝ (fun u => R.bend (a,u)) z :=
    ((bend_cd hu).differentiableAt (by simp)).comp z (f := fun u => (a,u)) (by fun_prop)
  have hd := ((hasDerivAt_id' z).smul_const (P.r x)).add ht.hasDerivAt
  have he : (fun u => R.beam (a,u)) = fun u => u • P.r x + R.bend (a,u) :=
    funext (R.beam_eq a)
  have hh := beam_velocity hi ha hx hu
  change (P.lam x*z) • deriv (fun u => R.beam (a,u)) z = P.F x P.w₀ (R.beam (a,z)) 0 at hh
  rw [he,show deriv (fun u => u • P.r x + R.bend (a,u)) z = _ from hd.deriv,one_smul,
    smul_add] at hh
  change (P.lam x*z) • deriv (fun u => R.bend (a,u)) z =
    P.F x P.w₀ (R.beam (a,z)) 0 - P.A₀ x (z • P.r x)
  rw [map_smul,show P.A₀ x (P.r x) = _ from (ha.spectral hx).2.1.1,smul_smul,mul_comm z]
  exact eq_sub_of_add_eq' hh

theorem Branch.bend_error (h : R.Branch r M) (hu : (a₀,z) ∈ window K D r)
    {v : Launch q n d} (hv : ‖v‖ ≤ M) (hc : |c| ≤ M) :
    ‖fderiv ℝ R.bend (a₀,z) (v,c*z)‖ ≤ 3*M^2*z^2 := by
  have hz := (abs_le.mpr hu.2).trans h.width
  have hp := h.curve.pos
  have hm : ‖(v,c*z)‖ ≤ M := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_mul]
    exact max_le hv ((mul_le_mul hc hz (abs_nonneg _) hp.le).trans_eq (mul_one _))
  have hd := (h.usable hu).valid.1.differentiableAt (by simp)
  unfold bend; rw [Tracking.quadratic hd,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm (3*M^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_add_le _ _).trans
  have ht := ((fderiv ℝ R.mechanism.b (a₀,z)).le_of_opNorm_le (h.curve.deriv _ hu) (v,c*z)).trans
    (mul_le_mul_of_nonneg_left hm hp.le)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add ht (mul_le_mul (mul_le_mul_of_nonneg_left hc zero_le_two)
    (h.curve.size _ hu) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Plant
end Passage
end ReturnLaws
