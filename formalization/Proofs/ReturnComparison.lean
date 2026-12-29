module

public import Statement
public import Proofs.ReturnRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two physical states inside the relative error bound -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {a₀ : Launch q n d} {u : Launch q n d × ℝ} {v : Vec n}
variable {w' wₛ : Vec d} {y' Y : Vec n} {B p : ℝ}

def charge (M : ℝ) := 10*M + 10*M^2

structure Comparison (R : Plant K D γ ρ) (i : Vec q) (r M e x p z B : ℝ)
    (w w' wₛ : Vec d) (y y' : Vec n) : Prop where
  branch : R.Branch r M
  field : R.Bounds M
  place : (axis D i x,z) ∈ window K D r
  amp : |z| = p
  step : e ∈ Ioc 0 1
  tiny : M*e ≤ 1
  factor : 1 ≤ B
  cost : e*B ≤ 1
  moved : ‖w'-(D i).w₀‖ ≤ M*e
  star : ‖w'-wₛ‖ ≤ e^2
  ref : ‖y'‖ ≤ e^2
  slow : ‖w-w'‖ ≤ e*B*p
  fast : ‖y-y'-R.beam (axis D i x,z)‖ ≤ e*B*p
  linear : ‖R.tangentAt i x e wₛ - R.tangentAt i x 0 (D i).w₀‖ ≤ M*e

namespace Comparison
variable (h : R.Comparison i r M e x p z B w w' wₛ y y')
include h

theorem pos : 0 < M := h.field.pos
theorem nonneg : 0 ≤ p := (abs_nonneg _).trans_eq h.amp
theorem small : e*B*p ≤ p := mul_le_of_le_one_left h.nonneg h.cost
theorem beam : ‖R.beam (axis D i x,z)‖ ≤ 2*p := by
  rw [← h.amp]; exact h.branch.size_beam h.place

theorem diff : ‖y-y'‖ ≤ 3*p :=
  (norm_le_norm_sub_add (y-y') (R.beam (axis D i x,z))).trans
    ((add_le_add (h.fast.trans h.small) h.beam).trans_eq (by ring))

theorem slow_rate :
    ‖(R.values i e x w y).2.1 - (R.values i e x w' y').2.1‖ ≤ 4*M*p := by
  have hp := h.pos
  have hv := h.nonneg
  have he := h.step
  apply (h.field.slow_pair ..).trans
  have hr : ‖y'‖ ≤ 1 := h.ref.trans (pow_le_one₀ he.1.le he.2)
  exact (add_le_add (mul_le_mul_of_nonneg_left h.diff hp.le)
    (mul_le_mul (mul_le_of_le_one_right hp.le hr)
      (h.slow.trans h.small) (norm_nonneg _) hp.le)).trans_eq (by ring)

theorem perturbed :
    let b := R.beam (axis D i x,z)
    ‖R.quick i x e w y - R.quick i x e w' (y'+b) -
      R.tangentAt i x e wₛ (y-y'-b)‖ ≤
      M*(e^2+3*p)*(e*B*p) + M*(e^2+2*p)*(e*B*p) := by
  let b := R.beam (axis D i x,z)
  have hp := h.pos
  have hv := h.nonneg
  have hB := one_pos.trans_le h.factor
  have he := h.step.1
  have hw : ‖w-wₛ‖ ≤ e^2+3*p :=
    (norm_sub_le_norm_sub_add_norm_sub _ w' _).trans
      ((add_le_add (h.slow.trans h.small) h.star).trans (by linarith))
  have hy : ‖y‖ ≤ e^2+3*p :=
    (norm_le_norm_sub_add _ y').trans ((add_le_add h.diff h.ref).trans_eq (add_comm ..))
  have hy' : ‖y'+b‖ ≤ e^2+2*p := (norm_add_le ..).trans (add_le_add h.ref h.beam)
  have hh := h.field.linear_pair i (by simp; positivity : |x-x| ≤ e^2+3*p) hw
    (by simp; positivity : |e-e| ≤ e^2+3*p) hy (hy'.trans (by linarith)) w'
  rw [← sub_sub] at hh
  apply hh.trans
  exact add_le_add (mul_le_mul_of_nonneg_left h.fast (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hy' hp.le) h.slow (norm_nonneg _) (by positivity))

theorem frozen :
    let b := R.beam (axis D i x,z)
    let A := R.tangentAt i x e wₛ
    let A₀ := R.tangentAt i x 0 (D i).w₀
    ‖R.quick i x e w' (y'+b) - R.quick i x e w' y' - R.quick i x 0 (D i).w₀ b -
      (A-A₀) b‖ ≤ M*(2*p)*e^2 + ((M*e^2)*(2*p) + p^2*(M*(M*e))) := by
  let b := R.beam (axis D i x,z)
  have hp := h.pos
  have hv := h.nonneg
  have h₁ := (h.field.quick_sum i x e w' y' b).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h.beam hp.le) h.ref (norm_nonneg _) (by positivity))
  have h₂ := h.branch.change h.field h.place h.step.1 h.tiny h.moved h.star
  rw [← sq_abs z,h.amp] at h₂
  apply le_trans _ (add_le_add h₁ h₂)
  apply le_trans _ (norm_add_le _ _)
  exact le_of_eq (congrArg norm (by dsimp only [b]; abel))

theorem error_budget {u : Vec n} (hu : ‖u‖ ≤ 3*M^2*z^2) :
    let b := R.beam (axis D i x,z)
    let A := R.tangentAt i x e wₛ
    let A₀ := R.tangentAt i x 0 (D i).w₀
    let v := R.bend (axis D i x,z)
    let k := R.quick i x 0 (D i).w₀ b - A₀ (z • (D i).r x) + e • u
    ‖R.quick i x e w y - R.quick i x e w' y' - k - A (y-y'-v)‖ ≤
      charge M*p*(e^2+e*B*p) := by
  let a := axis D i x
  let A := R.tangentAt i x e wₛ
  let A₀ := R.tangentAt i x 0 (D i).w₀
  have hm := h.pos
  have hp := h.nonneg
  have he := h.step.1
  have hB := h.factor
  have hh : z^2 = p^2 := (sq_abs z).symm.trans (congrArg (·^2) h.amp)
  have h₁ := (A-A₀).le_of_opNorm_le h.linear (R.bend (a,z))
  have h₂ := h.branch.size_bend h.place
  rw [hh] at h₂ hu
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : ‖e • u‖ ≤ e*(3*M^2*p^2) := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left hu he.le
  have hl := add_le_add (add_le_add h.perturbed h.frozen)
    ((norm_sub_le _ _).trans (add_le_add h₃ h₄))
  refine le_trans ?_ (le_trans hl ?_)
  · apply le_trans _ ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    apply le_of_eq
    congr 1
    simp only [A,A₀,a,beam_eq,axis,pin,sub_apply,map_sub,map_add]
    abel
  have ht := mul_le_mul_of_nonneg_right h.cost (show 0 ≤ M*e^2*p by positivity)
  have hz := mul_le_mul_of_nonneg_right hB (show 0 ≤ M*e*p^2 by positivity)
  have hz' := mul_le_mul_of_nonneg_right hB (show 0 ≤ M^2*e*p^2 by positivity)
  unfold charge
  linarith only [ht,hz,hz',show 0 ≤ M*e^2*p by positivity,show 0 ≤ M^2*e^2*p by positivity,
    show 0 ≤ M*e*B*p^2 by positivity,show 0 ≤ M^2*e*B*p^2 by positivity]

end Comparison
end Plant
end Passage
end ReturnLaws
