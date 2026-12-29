module

public import Statement
public import Proofs.GradeRates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The full reduction polynomial and its two diagonal blocks -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def fullTerm (G : Graded n g q) (J i : ℕ) (ξ : Vec q) (x : ℝ) :=
  coeff i (fun e => G.transformed J (ξ,e,x))

def fullPoly (G : Graded n g q) (J : ℕ) (p : Args q) :=
  trunc J (fun i => G.fullTerm J i p.1 p.2.2) p.2.1

def remainder (G : Graded n g q) (J : ℕ) (p : Args q) :=
  G.transformed J p - G.fullPoly J p

def lower (G : Graded n g q) (J : ℕ) (p : Args q) :=
  lowerBlock g (G.fullPoly J p)

theorem fullPoly_zero (G : Graded n g q) (J : ℕ) (ξ : Vec q) (x : ℝ) :
    G.fullPoly J (ξ,0,x) = G.baseMat ξ x := by
  rw [fullPoly,trunc,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [pow_zero,one_smul,fullTerm,coeff_zero,G.transformed_zero]
  intro i _ hi
  rw [zero_pow hi,op_zero_smul]

theorem fullPoly_group (G : Graded n g q) (J : ℕ) (p : Args q) :
    groupBlock g (G.fullPoly J p) = G.reduced J p := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [groupBlock,fullPoly,reduced,star,polynomial,term,trunc,
    ContinuousLinearMap.comp_apply,sum_apply,smul_apply,map_sum,map_smul]
  rfl

theorem fullPoly_block (h : Valid g (G.A ξ) (G.R ξ) J a b r) (hx : x ∈ Icc a b) (e : ℝ) :
    blockPart g (G.fullPoly J (ξ,e,x)) = G.fullPoly J (ξ,e,x) := by
  change diagonal n g (G.fullPoly J (ξ,e,x)) = _
  rw [fullPoly,trunc,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  exact congrArg ((e^i) • ·) (((h.1 J le_rfl).2 x hx).2 i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem Regular.fullTerm_smooth (hr : G.Regular J (ξ,0,x)) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun z : Vec q × ℝ => G.fullTerm J i z.1 z.2) (ξ,x) := by
  let W := fun u : Vec q × ℝ => fun t => G.transformed J (u.1,t,u.2)
  have hw : ContDiffAt ℝ ∞ (Function.uncurry W) ((ξ,x),0) :=
    hr.full_smooth.comp ((ξ,x),0) (f := fun z : (Vec q × ℝ) × ℝ => (z.1.1,z.2,z.1.2))
      (by fun_prop)
  exact coeff_smooth hw i

theorem Regular.fullPoly_smooth (hr : G.Regular J (ξ,0,x)) (e : ℝ) :
    ContDiffAt ℝ ∞ (G.fullPoly J) (ξ,e,x) := by
  unfold fullPoly trunc
  apply ContDiffAt.sum
  intro i _
  exact ((contDiffAt_snd.fst : ContDiffAt ℝ ∞ (fun p : Args q => p.2.1) (ξ,e,x)).pow i).smul
    ((hr.fullTerm_smooth i).comp (ξ,e,x) (f := fun p : Args q => (p.1,p.2.2)) (by fun_prop))

theorem Regular.lower_smooth (hr : G.Regular J (ξ,0,x)) (e : ℝ) :
    ContDiffAt ℝ ∞ (G.lower J) (ξ,e,x) :=
  (contDiffAt_const.clm_comp (hr.fullPoly_smooth e)).clm_comp contDiffAt_const

end Graded
end ReturnLaws
