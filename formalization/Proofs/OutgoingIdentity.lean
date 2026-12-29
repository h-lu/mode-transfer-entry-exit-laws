module

public import Statement
public import Proofs.OutgoingUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The selected orbit, its outward derivative and the exact past integral -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {a : Launch q n d} {u : Launch q n d × ℝ}
namespace Hit
variable (h : R.Hit r M δ i x σ)
include h

theorem reaches (ht : t ≤ ((D i).out δ x σ).2) :
    ‖((D i).out δ x σ).1 t‖ ≤ δ := by
  rcases ht.eq_or_lt with he|he
  · rw [he,h.selected.2.2.1]
  exact (h.selected.2.2.2 _ he).le

theorem follows (ht : t ≤ ((D i).out δ x σ).2) :
    ((D i).out δ x σ).1 t = R.lane i x σ t :=
  h.chosen.2 (ht.trans_eq h.chosen.1)

theorem points_out :
    Outward ((D i).out δ x σ).1 ((D i).out δ x σ).2 := by
  let Z := (D i).out δ x σ
  have h₁ := h.selected.1 _ le_rfl
  have h₂ := h.velocity (s := Z.2) (le_of_eq h.chosen.1)
  have he := h.follows le_rfl
  have hp : 0 < ‖Z.1 Z.2‖ := h.pos.trans_eq h.selected.2.2.1.symm
  have hp' := hp.trans_eq (congrArg norm he)
  have d₁ := h₁.norm_sq.sqrt (by exact (sq_pos_of_pos hp).ne')
  have d₂ := h₂.norm_sq.sqrt (by exact (sq_pos_of_pos hp').ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at d₁ d₂
  have ho := h.outward
  unfold Outward at *
  rw [← h.chosen.1,d₂.deriv] at ho
  rw [d₁.deriv,he]
  exact ho

theorem defect_bound :
    let P := D i
    let Z := P.out δ x σ
    ∃ B, ∀ t ≤ Z.2, ‖P.F x P.w₀ (Z.1 t) 0 - P.A₀ x (Z.1 t)‖ ≤
      B * Real.exp (2*P.lam x*t) := by
  let P := D i
  let a := axis D i x
  let f (u : ℝ) := R.defect (a.1,σ*u,R.direction (a,σ*u))
  have hc : ContinuousOn f (Icc 0 r) := by
    intro u hu
    have hd := (R.direction_cd (h.size.along h.mem h.sign hu).valid).continuousAt.comp
      (f := fun z : ℝ => (a,σ*z)) (x := u) (by fun_prop)
    exact (R.defect_cd.continuous.continuousAt.comp (f := fun z : ℝ =>
      (a.1,σ*z,R.direction (a,σ*z))) (by fun_prop)).continuousWithinAt
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨B,fun t ht => ?_⟩
  let u := Real.exp (P.lam x*t)
  have he := R.defect_mul a.1 (σ*u) (R.direction (a,σ*u))
  rw [show R.matrix (a.1,0) = P.A₀ x from
    (R.base_eq h.index (h.side.entry.finish h.join_mem).1).symm] at he
  change (σ*u)^2 • f u = (R.pulse ((axis D i x).1,R.lane i x σ t)).2 - (D i).A₀ x (R.lane i x σ t) at he
  rw [← h.fast_eq (h.reaches ht),h.follows ht,← he,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    mul_pow,sq σ,sign_square h.sign,one_mul,mul_comm]
  have hu : u^2 = Real.exp (2*P.lam x*t) := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [hu]
  exact mul_le_mul_of_nonneg_right (hb u (h.range (ht.trans_eq h.chosen.1))) (Real.exp_pos _).le

theorem formula (hs : s ≤ ((D i).out δ x σ).2) :
    let P := D i
    let Z := P.out δ x σ
    let f := fun t => NormedSpace.exp ((s-t) • P.A₀ x)
      (P.F x P.w₀ (Z.1 t) 0 - P.A₀ x (Z.1 t))
    IntegrableOn f (Iic s) ∧ Z.1 s = (σ*Real.exp (P.lam x*s)) • P.r x + ∫ t in Iic s, f t := by
  let P := D i
  let Z := P.out δ x σ
  let l := P.lam x
  let w := fun t => (σ*Real.exp (l*t)) • P.r x
  let g := fun t => P.F x P.w₀ (Z.1 t) 0 - P.A₀ x (Z.1 t)
  have hl : 0 < l := h.rate
  obtain ⟨d,h₁,h₂⟩ := exists_between (show absc (P.A₀ x) < 2*l by change l < 2*l; linarith)
  obtain ⟨B,hb⟩ := h.defect_bound
  obtain ⟨k,hk⟩ := metric _ h₁
  have he (t) (ht : t ≤ s) : HasDerivAt (fun t => Z.1 t - w t)
      (P.A₀ x (Z.1 t - w t) + g t) t := by
    have hd := ((((hasDerivAt_id' t).const_mul l).exp.const_mul σ).smul_const (P.r x))
    apply ((h.selected.1 _ (ht.trans hs)).sub hd).congr_deriv
    dsimp only [w,g,P,Z,l]
    rw [map_sub,map_smul,(h.side.spectral h.join_mem).2.1.1]
    module
  have hc : ContinuousOn g (Iic s) := by
    have hz : ContinuousOn Z.1 (Iic s) := fun _ ht =>
      (h.selected.1 _ (le_trans ht hs)).continuousAt.continuousWithinAt
    have hh := (R.excess_cd.continuous.comp_continuousOn
      (continuousOn_const (c := (axis D i x).1) |>.prodMk hz)).snd.snd
    apply (hh.sub ((P.A₀ x).continuous.comp_continuousOn hz)).congr
    intro t ht
    exact congrArg (· - P.A₀ x (Z.1 t)) (h.fast_eq (h.reaches (le_trans ht hs))).symm
  have hh := improper hk h₂ h.selected.2.1 he hc (fun t ht => hb t (ht.trans hs))
  exact ⟨hh.1,(sub_eq_iff_eq_add'.mp hh.2.symm)⟩

end Hit

end Plant
end Passage
end ReturnLaws
