module

public import Statement
public import Proofs.AdjointSolve
public import Proofs.JetClose

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Finite sections of the dual row and the exact formal residual -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ → ℝ → E}

def poly (p : ℕ → ℝ → E) (k : ℕ) (x e : ℝ) := trunc k (fun i => p i x) e

theorem poly_zero (p : ℕ → ℝ → E) (k : ℕ) (x : ℝ) :
    poly p k x 0 = p 0 x := by
  rw [poly,trunc,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro i _ hi
  simp [zero_pow hi]

theorem poly_base (p : ℕ → ℝ → E) (x e : ℝ) : poly p 0 x e = p 0 x := by
  simp [poly,trunc]

theorem poly_step (p : ℕ → ℝ → E) (k : ℕ) (x e : ℝ) :
    poly p (k+1) x e = poly p k x e + e^(k+1) • p (k+1) x :=
  Finset.sum_range_succ _ _

theorem poly_cd (hp : ∀ i ≤ k, ContDiffAt ℝ ∞ (p i) x) (e : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (poly p k)) (x,e) := by
  unfold Function.uncurry poly trunc
  exact ContDiffAt.sum fun i hi => (contDiffAt_snd.pow i).smul
    ((hp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).comp _ contDiffAt_fst)

theorem poly_e (p : ℕ → ℝ → E) (k : ℕ) (x : ℝ) : ContDiff ℝ ∞ (poly p k x) := by
  unfold poly trunc
  exact ContDiff.sum fun _ _ => (contDiff_id.pow _).smul contDiff_const

def change (p : ℕ → ℝ → E) (k : ℕ) (x e : ℝ) :=
  deriv (fun y => poly p k y e) x

theorem change_cd (hp : ∀ i ≤ k, ContDiffAt ℝ ∞ (p i) x) (e : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (change p k)) (x,e) := by
  apply partial_smooth (f := fun z : ℝ × ℝ => fun y => poly p k y z.2)
    (g := Prod.fst) _ contDiffAt_fst
  exact (poly_cd hp e).comp ((x,e),x) (f := fun z => (z.2,z.1.2)) (by fun_prop)

theorem change_step (hp : ∀ i ≤ k+1, ContDiffAt ℝ ∞ (p i) x) (e : ℝ) :
    change p (k+1) x e = change p k x e + e^(k+1) • deriv (p (k+1)) x := by
  have h₁ := ((poly_cd (k := k) (fun _ hi => hp _ (hi.trans (Nat.le_succ _))) e).comp x
    (f := fun y => (y,e)) (by fun_prop)).differentiableAt (by simp)
  have h₂ := (hp _ le_rfl).differentiableAt (by simp)
  unfold change
  simp only [poly_step]
  exact (h₁.hasDerivAt.add (h₂.hasDerivAt.const_smul (e^(k+1)))).deriv

def residual (B : ℝ → ℝ → Op n) (D : DualSeries n) (k : ℕ) (x e : ℝ) : Row n :=
  e • change D.row k x e + (poly D.row k x e).comp (B x e) -
    poly D.α k x e • poly D.row k x e

def term (B : ℝ → ℝ → Op n) (D : DualSeries n) (k j : ℕ) (x : ℝ) :=
  coeff j (residual B D k x)

structure Regular (D : DualSeries n) (k : ℕ) (x : ℝ) : Prop where
  row : ∀ i ≤ k, ContDiffAt ℝ ∞ (D.row i) x
  scalar : ∀ i ≤ k, ContDiffAt ℝ ∞ (D.α i) x

theorem Regular.mono (h : Regular D k x) (hi : i ≤ k) : Regular D i x :=
  ⟨fun _ hj => h.row _ (hj.trans hi),fun _ hj => h.scalar _ (hj.trans hi)⟩

theorem Regular.residual_cd (h : Regular D k x)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (x,e)) :
    ContDiffAt ℝ ∞ (Function.uncurry (residual B D k)) (x,e) :=
  ((contDiffAt_snd.smul (change_cd h.row e)).add ((poly_cd h.row e).clm_comp hB)).sub
    ((poly_cd h.scalar e).smul (poly_cd h.row e))

theorem Regular.term_cd (h : Regular D k x)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (x,0)) (j : ℕ) :
    ContDiffAt ℝ ∞ (term B D k j) x := coeff_smooth (h.residual_cd hB) j

theorem residual_zero (B : ℝ → ℝ → Op n) (D : DualSeries n) (k : ℕ) (x : ℝ) :
    residual B D k x 0 = (D.row 0 x).comp (B x 0) - D.α 0 x • D.row 0 x := by
  rw [residual,zero_smul,zero_add,poly_zero,poly_zero]

theorem right_coeff {f g : ℝ → E} (h : f =ᶠ[𝓝[≥] 0] g) (i : ℕ) :
    coeff i f = coeff i g := by
  unfold coeff
  rw [h.iteratedDerivWithin_eq (h.eq_of_nhdsWithin self_mem_Ici)]

end Adjoint
end ReturnLaws
