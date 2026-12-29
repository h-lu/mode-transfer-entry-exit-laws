module

public import Statement
public import Proofs.ReductionSmooth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## An exact update of the moved coefficient and its Taylor coefficients -/

set_option synthInstance.maxHeartbeats 160000
variable {n : ℕ}

theorem op_smul_add (r : ℝ) (U V : Op n) : r • (U+V) = r • U + r • V :=
  smul_add _ _ _

theorem op_smul_sub (r : ℝ) (U V : Op n) : r • (U-V) = r • U - r • V :=
  smul_sub _ _ _

theorem moved_prod (A R S : ℝ → Op n) {e x : ℝ}
    (hr : (R x).IsInvertible) (hs : (R x * S x).IsInvertible)
    (hR : DifferentiableAt ℝ R x) (hS : DifferentiableAt ℝ S x) :
    S x * moved A (fun y => R y * S y) e x =
      moved A R e x * S x - e • deriv S x := by
  have h₁ := (inversePair_iff.mpr hr).2
  have h₂ := (inversePair_iff.mpr hs).1
  have h₃ : S x * (R x * S x).inverse = (R x).inverse := by
    calc
      _ = ((R x).inverse * R x) * (S x * (R x * S x).inverse) := by rw [h₁,one_mul]
      _ = _ := by rw [mul_assoc,← mul_assoc (R x),h₂,mul_one]
  simp only [moved,deriv_fun_mul hR hS]
  rw [← mul_assoc,h₃,mul_assoc (R x).inverse,sub_mul,op_smul_mul,
    op_smul_add,← sub_sub, mul_sub,op_mul_smul,← mul_assoc (R x).inverse,h₁,one_mul,← mul_assoc (A x)]

theorem moved_step (A R X : ℝ → Op n) {e x : ℝ} (d : ℕ)
    (hr : (R x).IsInvertible) (hs : (R x * (1+e^d • X x)).IsInvertible)
    (hR : DifferentiableAt ℝ R x) (hX : DifferentiableAt ℝ X x) :
    let V := moved A (fun y => R y * (1+e^d • X y)) e x
    let W := moved A R e x
    V = W + e^d • (W * X x - X x * V - e • deriv X x) := by
  let S := fun y => 1+e^d • X y
  have hS : HasDerivAt S (e^d • deriv X x) x :=
    (hX.hasDerivAt.const_smul (e^d)).const_add 1
  have he := moved_prod (e := e) A R S hr hs hR hS.differentiableAt
  rw [hS.deriv] at he
  unfold S at he
  rw [add_mul,one_mul,mul_add,mul_one,op_smul_mul,op_mul_smul,smul_comm e (e^d)] at he
  dsimp only
  rw [op_smul_sub,op_smul_sub]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr he using 1
  abel


theorem coeff_update {W V : ℝ → Op n} {d i : ℕ}
    (hW : ContDiffAt ℝ ∞ W 0) (hV : ContDiffAt ℝ ∞ V 0)
    (h₀ : V 0 = W 0) (X Y : Op n) (hi : i ≤ d)
    (he : ∀ᶠ e in 𝓝 (0 : ℝ), V e = W e + e^d • (W e * X - X * V e - e • Y)) :
    coeff i V = coeff i W + if i = d then W 0 * X - X * W 0 else 0 := by
  let K := fun e => W e * X - X * V e - e • Y
  have hK : ContDiffAt ℝ ∞ K 0 :=
    ((hW.mul contDiffAt_const).sub (contDiffAt_const.mul hV)).sub
      (contDiffAt_id.smul contDiffAt_const)
  have hP : ContDiffAt ℝ ∞ (fun e : ℝ => e^d • K e) 0 :=
    (contDiffAt_id.pow d).smul hK
  rw [coeff_congr (g := fun e => W e + e^d • K e) he i,coeff_add hW hP,
    coeff_monomial hK hi]
  simp [K,h₀]

namespace Graded
open Reduction
variable {g q : ℕ} {G : Graded n g q} {j : ℕ} {ξ : Vec q} {x : ℝ}

theorem Regular.smooth_e (h : G.Regular j (ξ,0,x)) :
    ContDiffAt ℝ ∞ (fun t => G.transformed j (ξ,t,x)) 0 :=
  h.full_smooth.comp 0 (f := fun t : ℝ => (ξ,t,x)) (by fun_prop)

theorem Regular.diff_x {e : ℝ} (h : G.Regular j (ξ,e,x)) :
    DifferentiableAt ℝ (fun y => G.frameAt j (ξ,e,y)) x :=
  (h.basis_smooth.comp x (f := fun y => (ξ,e,y)) (by fun_prop)).differentiableAt (by simp)

theorem Regular.update (hg : g ≤ n) (hs : Separated g (G.baseMat ξ x))
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), G.Regular j (ξ,t,x))
    (h' : ∀ᶠ t in 𝓝 (0 : ℝ), G.Regular (j+1) (ξ,t,x))
    {i : ℕ} (hi : i ≤ j+1) :
    let W := fun t => G.transformed j (ξ,t,x)
    let V := fun t => G.transformed (j+1) (ξ,t,x)
    let X := G.correction j (ξ,x)
    coeff i V = coeff i W + if i = j+1 then W 0 * X - X * W 0 else 0 := by
  let X := fun y => G.correction j (ξ,y)
  have hX : DifferentiableAt ℝ X x :=
    ((h.self_of_nhds.correction_smooth hg hs).comp x (f := fun y => (ξ,y))
      (by fun_prop)).differentiableAt (by simp)
  apply coeff_update h.self_of_nhds.smooth_e h'.self_of_nhds.smooth_e
    (by simp) (X x) (deriv X x) hi
  filter_upwards [h,h'] with e he he'
  have hi := he'.invertible
  rw [frameAt_succ] at hi
  have hr : (fun y => G.frameAt (j+1) (ξ,e,y)) =
      fun y => G.frameAt j (ξ,e,y) * (1 + e^(j+1) • X y) :=
    funext fun y => G.frameAt_succ j _
  change moved (G.A ξ e) (fun y => G.frameAt (j+1) (ξ,e,y)) e x =
    G.transformed j (ξ,e,x) + e^(j+1) • (G.transformed j (ξ,e,x) * X x -
      X x * moved (G.A ξ e) (fun y => G.frameAt (j+1) (ξ,e,y)) e x - e • deriv X x)
  rw [hr]
  exact moved_step (G.A ξ e) _ X (e := e) (j+1) he.invertible hi he.diff_x hX


theorem block_coeff (hg : g ≤ n) (hs : Separated g (G.baseMat ξ x))
    (hb : blockPart g (G.baseMat ξ x) = G.baseMat ξ x)
    (h : ∀ m ≤ j, ∀ᶠ t in 𝓝 (0 : ℝ), G.Regular m (ξ,t,x)) (i : ℕ) (hi : i ≤ j) :
    let U := coeff i (fun t => G.transformed j (ξ,t,x))
    blockPart g U = U := by
  induction j generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa using hb
  | succ j ih =>
    have hu := Regular.update hg hs (h j (by omega)) (h (j+1) le_rfl) hi
    dsimp only at hu ⊢
    rw [hu]
    rcases hi.eq_or_lt with rfl|hl
    · rw [ite_eq_left rfl,← add_sub_assoc]
      exact (solve_unique hg (by rwa [transformed_zero])
        (coeff (j+1) (fun t => G.transformed j (ξ,t,x)))).1.2
    · rw [ite_eq_right hl.ne,add_zero]
      exact ih (fun m hm => h m (by omega)) i (by omega)

end Graded
end ReturnLaws

