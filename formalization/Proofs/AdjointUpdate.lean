module

public import Statement
public import Proofs.AdjointSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Triangular row update with the derivative and all lower coefficients retained -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}


def increment (B : ℝ → ℝ → Op n) (D : DualSeries n) (k : ℕ) (x e : ℝ) :=
  e • deriv (D.row (k+1)) x + (D.row (k+1) x).comp (B x e) -
    poly D.α k x e • D.row (k+1) x - D.α (k+1) x • poly D.row (k+1) x e

theorem update (h : Regular D (k+1) x) (B : ℝ → ℝ → Op n) (e : ℝ) :
    residual B D (k+1) x e = residual B D k x e + e^(k+1) • increment B D k x e := by
  unfold residual increment
  rw [change_step h.row,poly_step,poly_step,smul_eq_mul (e^(k+1)) (D.α (k+1) x)]
  rw [smul_add,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,add_smul,
    smul_add,smul_comm e (e^(k+1)),smul_comm (poly D.α k x e) (e^(k+1)),
    ← smul_smul,smul_sub,smul_sub]
  simp only [smul_add]
  abel

theorem increment_cd (D : DualSeries n) (hB : ContDiffAt ℝ ∞ (B x) 0) (k : ℕ) :
    ContDiffAt ℝ ∞ (increment B D k x) 0 :=
  (((contDiffAt_id.smul (contDiffAt_const (c := deriv (D.row (k+1)) x))).add
    ((contDiffAt_const (c := D.row (k+1) x)).clm_comp hB)).sub
    ((poly_e D.α k x).contDiffAt.smul (contDiffAt_const (c := D.row (k+1) x)))).sub
    ((contDiffAt_const (c := D.α (k+1) x)).smul (poly_e D.row (k+1) x).contDiffAt)

theorem step_term (h : Regular D (k+1) x)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (x,0)) (hi : i ≤ k+1) :
    term B D (k+1) i x = term B D k i x +
      if i = k+1 then (D.row (k+1) x).comp (B x 0) - D.α 0 x • D.row (k+1) x -
        D.α (k+1) x • D.row 0 x else 0 := by
  have h₁ : ContDiffAt ℝ ∞ (B x) 0 := hB.comp 0 (f := fun e => (x,e)) (by fun_prop)
  have h₂ : ContDiffAt ℝ ∞ (residual B D k x) 0 :=
    ((h.mono (Nat.le_succ _)).residual_cd hB).comp 0 (f := fun e => (x,e)) (by fun_prop)
  have hr := increment_cd D h₁ k
  have he : residual B D (k+1) x = fun e => residual B D k x e +
      e^(k+1) • increment B D k x e := funext (update h B)
  have hp : ContDiffAt ℝ ∞ (fun e => e^(k+1) • increment B D k x e) 0 :=
    (contDiffAt_id.pow _).smul hr
  rw [term,he,coeff_add h₂ hp,coeff_monomial hr hi]
  simp only [increment,zero_smul,zero_add,poly_zero,term]

theorem stable_term (h : Regular D k x) (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (x,0))
    (hi : i ≤ k) : term B D k i x = term B D i i x := by
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [step_term h hB (hj.trans (Nat.le_succ j)),ite_eq_right
      (Nat.ne_of_lt (Nat.lt_succ_of_le hj)),add_zero,ih (h.mono (Nat.le_succ _))]

theorem term_congr {C : ℝ → ℝ → Op n} (D : DualSeries n) (i k : ℕ)
    (he : B x =ᶠ[𝓝[≥] 0] C x) :
    term B D k i x = term C D k i x := by
  apply right_coeff
  filter_upwards [he] with e h
  rw [residual,residual,h]

structure Match (D T : DualSeries n) (k : ℕ) (I : Set ℝ) : Prop where
  row : ∀ j ≤ k, EqOn (D.row j) (T.row j) I
  scalar : ∀ j ≤ k, EqOn (D.α j) (T.α j) I

theorem poly_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ → ℝ → E}
    (hh : ∀ j ≤ k, EqOn (p j) (q j) I) (hx : x ∈ I) (e : ℝ) :
    poly p k x e = poly q k x e := by
  unfold poly trunc
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [hh _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx]

theorem Match.change_eq (h : Match D T k I) (hx : x ∈ I) (hu : UniqueDiffOn ℝ I)
    (hD : Regular D k x) (hT : Regular T k x) (e : ℝ) :
    change D.row k x e = change T.row k x e := by
  have hd (Z : DualSeries n) (hz : Regular Z k x) :
      HasDerivAt (fun y => poly Z.row k y e) (change Z.row k x e) x :=
    (((poly_cd hz.row e).comp x (f := fun y => (y,e)) (by fun_prop)).differentiableAt
      (by simp)).hasDerivAt
  have ha : HasDerivWithinAt (fun y => poly D.row k y e) (change T.row k x e) I x :=
    (hd T hT).hasDerivWithinAt.congr (fun _ hy => poly_congr h.row hy e) (poly_congr h.row hx e)
  exact ((hd D hD).hasDerivWithinAt.derivWithin (hu x hx)).symm.trans
    (ha.derivWithin (hu x hx))

theorem Match.term_eq (h : Match D T k I) (hx : x ∈ I) (hu : UniqueDiffOn ℝ I)
    (hD : Regular D k x) (hT : Regular T k x) (B : ℝ → ℝ → Op n) (j : ℕ) :
    term B D k j x = term B T k j x := by
  apply coeff_congr
  filter_upwards with e
  rw [residual,residual,h.change_eq hx hu hD hT,poly_congr h.row hx,poly_congr h.scalar hx]

end Adjoint
end ReturnLaws
