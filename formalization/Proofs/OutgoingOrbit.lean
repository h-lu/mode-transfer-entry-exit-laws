module

public import Statement
public import Proofs.OutgoingRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differential equation of the physical signed branch -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}
variable {a : Launch q n d} {u : Launch q n d × ℝ}

def bend (R : Plant K D γ ρ) (u : Launch q n d × ℝ) := u.2^2 • R.mechanism.b u

theorem beam_eq (R : Plant K D γ ρ) (a : Launch q n d) (z : ℝ) :
    R.beam (a,z) = z • a.2.2 + R.bend (a,z) := by
  simp [beam,direction,bend,smul_add,smul_smul,sq]

theorem beam_algebra {A : Op n} {l : ℝ} {b b' D F : Vec n}
    (hl : 0 < l) (hv : A v = l • v)
    (h : z • b' = (l⁻¹ • A - (2:ℝ) • (1:Op n)) b + l⁻¹ • D)
    (he : z^2 • D = F - A (z • (v + z • b))) :
    (l*z) • ((v + z • b) + z • (b + z • b')) = F := by
  have hh := congrArg (l • ·) h
  simp only [sub_apply,smul_apply,one_apply_eq_self,smul_add,smul_sub,
    smul_inv_smul₀ hl.ne'] at hh
  rw [eq_add_of_sub_eq he.symm,map_smul,map_add,hv,map_smul]
  have h' := congrArg ((z^2) • ·) hh
  calc
    _ = (l*z) • v + (2*l*z^2) • b + z^2 • l • z • b' := by module
    _ = _ := by rw [h']; module

theorem beam_velocity (hi : i ∈ K) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v) (hu : R.Regular (axis D i x,z)) :
    let P := D i
    let f := fun u => R.beam (axis D i x,u)
    (P.lam x * z) • deriv f z = P.F x P.w₀ (f z) 0 := by
  let a := axis D i x
  let P := D i
  let b := fun u => R.mechanism.b (a,u)
  let v := P.r x
  have hh := hu.valid.2
  change z • deriv b z = R.mechanism.B (pin D i x v) (b z) + _ at hh
  rw [R.block_at hi (ha.entry.finish hx).1] at hh
  have hb : DifferentiableAt ℝ b z := (hu.valid.1.differentiableAt (by simp)).comp z
    (f := fun u => (a,u)) (by fun_prop)
  have hd := ((hasDerivAt_id' z).smul
    (((hasDerivAt_id' z).smul hb.hasDerivAt).const_add v)).deriv
  have he := R.defect_mul a.1 z (v + z • b z)
  have hf := R.excess_actual hi (ha.entry.finish hx).1 (left_mem_Icc.mpr R.radius.le)
    (mem_closedBall_self R.radius.le) (mem_closedBall_zero_iff.mpr hu.small.le)
  have hp : (R.pulse (a.1,z • (v + z • b z))).2 = P.F x P.w₀ (R.beam (a,z)) 0 :=
    congrArg (fun u => u.2.2) hf
  rw [hp,show R.matrix (a.1,0) = P.A₀ x from (R.base_eq hi (ha.entry.finish hx).1).symm] at he
  have ht := beam_algebra (ha.lam_pos hx) (ha.spectral hx).2.1.1
    (D := R.defect (a.1,z,v+z • b z)) hh he
  simp only [one_smul] at hd
  change (P.lam x*z) • deriv (fun u => u • (v + u • b u)) z = _
  rw [show deriv (fun u => u • (v + u • b u)) z = _ from hd]
  rw [add_comm (z • deriv b z),add_comm (z • (b z + z • deriv b z))]
  exact ht

def lane (R : Plant K D γ ρ) (i : Vec q) (x σ s : ℝ) :=
  R.beam (axis D i x,σ * Real.exp ((D i).lam x*s))

def duration (R : Plant K D γ ρ) (r δ σ : ℝ) (a : Launch q n d) :=
  Real.log (R.level r δ σ a) * a.2.1

def course (R : Plant K D γ ρ) (r δ : ℝ) (i : Vec q) (x σ : ℝ) : ExitPath n :=
  (R.lane i x σ,R.duration r δ σ (axis D i x))

theorem lane_deriv (hi : i ∈ K) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v)
    (hu : R.Regular (axis D i x,σ * Real.exp ((D i).lam x*s))) :
    HasDerivAt (R.lane i x σ) ((D i).F x (D i).w₀ (R.lane i x σ s) 0) s := by
  let l := (D i).lam x
  let f := fun t => R.beam (axis D i x,t)
  have hd : DifferentiableAt ℝ f (σ*Real.exp (l*s)) :=
    ((R.beam_cd hu.valid).differentiableAt (by simp)).comp _ (f := fun u => (axis D i x,u))
      (by fun_prop)
  have ht : HasDerivAt (fun t => σ*Real.exp (l*t)) (l*(σ*Real.exp (l*s))) s := by
    apply (((hasDerivAt_id' s).const_mul l).exp.const_mul σ).congr_deriv
    ring
  exact (hd.hasDerivAt.scomp s ht).congr_deriv (beam_velocity hi ha hx hu)

theorem radial_motion (R : Plant K D γ ρ) (hσ : |σ| = 1) (i : Vec q) (x s : ℝ) :
    ‖R.lane i x σ s‖ =
      R.radialTest σ (axis D i x) (Real.exp ((D i).lam x*s)) :=
  (R.radialTest_norm hσ _ (Real.exp_pos _).le).symm

theorem lane_outward (hσ : |σ| = 1) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v)
    (hu : R.Regular (axis D i x,σ*Real.exp ((D i).lam x*s))) : Outward (R.lane i x σ) s := by
  have hd := radialTest_deriv hσ (hu.radial.differentiableAt (by simp))
  have hg := ((hasDerivAt_id' s).const_mul ((D i).lam x)).exp
  have hh := hd.comp s hg
  unfold Outward
  rw [show (fun t => ‖R.lane i x σ t‖) = R.radialTest σ (axis D i x) ∘
      (fun t => Real.exp ((D i).lam x*t)) from funext (R.radial_motion hσ i x),hh.deriv]
  have := ha.lam_pos hx
  have hv := hu.rising
  exact mul_pos (lt_trans (by norm_num) hv) (by positivity)

end Plant
end Passage
end ReturnLaws
