module

public import Statement
public import Proofs.ShotTube

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Expansion about the transported ray and the radial Taylor identity -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
open VectorTaylor

def leading (S : Shot s) (e x : ℝ) := S.D.homogeneous x (S.D.P.unit e x) e

def colCost (K C : ℝ) (p : ℕ) := K * 2^p * C + K

def radialCost (K C : ℝ) (p : ℕ) :=
  K * 2^(p+2) + ((p:ℝ)+1) * (K*2^(p+2)+colCost K C p)

def tangentCost (K C : ℝ) (p : ℕ) := K * 2^p * (2*C) + radialCost K C p

theorem colCost_pos (hk : 0 < K) (hc : 0 < C) (p : ℕ) : 0 < colCost K C p := by
  unfold colCost
  positivity

theorem tangentCost_pos (hk : 0 < K) (hc : 0 < C) (p : ℕ) : 0 < tangentCost K C p := by
  unfold tangentCost radialCost colCost
  positivity

structure Shape (S : Shot s) (e d x r K L C : ℝ) : Prop where
  sharp : S.Sharp e d x C
  loose : S.Loose e d x
  box : S.D.Box e x r K L
  pos : 0 < C
  small : S.m e d x ≤ 1
  ball : 2*S.m e d x ≤ r

theorem Segment.shape (h : S.Segment a b e d r K L H) (hx : x ∈ Icc a b) :
    S.Shape e d x r K L (thickness K L H S.D.p) :=
  ⟨h.sharp hx,h.loose hx,(h.station _ hx).box,
    thickness_pos (h.station _ hx).box.pos h.thin.metric h.thin.initial _,
    (h.weight hx).2.trans h.thin.small,
    (mul_le_mul_of_nonneg_left (h.weight hx).2 (by norm_num : (0:ℝ) ≤ 2)).trans h.thin.ball⟩

namespace Shape
variable (h : S.Shape e d x r K L C)
include h

theorem m : 0 < S.m e d x := h.sharp.m
theorem j : 0 < S.j e d x := h.sharp.j
theorem size : ‖S.y e d x‖ ≤ 2*S.m e d x := h.loose.size h.box.line
theorem power : S.m e d x^S.D.p ≤ S.m e d x :=
  pow_le_of_le_one h.m.le h.small (by have := h.box.order; omega)

theorem radius : ‖S.m e d x • S.D.P.unit e x‖ = S.m e d x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.m,h.box.line.norm,mul_one]

theorem main :
    ‖S.source e d x - S.m e d x^(S.D.p+1) • S.leading e x‖ ≤
      colCost K C S.D.p * S.m e d x^(S.D.p+2) := by
  have hm := h.m
  have hk := h.box.pos
  have hc := h.pos
  have h₀ : ‖S.m e d x • S.D.P.unit e x‖ ≤ 2*S.m e d x := by rw [h.radius]; linarith
  have h₁ := h.box.data.lip h.box.order h.ball h.size h₀
  change ‖S.source e d x - _‖ ≤ _ * ‖S.z e d x‖ at h₁
  have h₂ := h.box.data.error (h₀.trans h.ball)
  rw [piece_scale,h.radius] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h.sharp.col (by positivity))
  rw [mul_pow] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.power (by positivity)) hk.le)
    (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₄ h₂).trans_eq ?_)
  unfold colCost
  ring


theorem radial :
    ‖S.D.current x e (S.y e d x) (S.y e d x) -
        ((S.D.p:ℝ)+1) • S.m e d x^(S.D.p+1) • S.leading e x‖ ≤
      radialCost K C S.D.p * S.m e d x^(S.D.p+2) := by
  have hk := h.box.pos
  have hb := h.size.trans h.ball
  have h₀ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h.size (S.D.p+2)) hk.le
  rw [mul_pow] at h₀
  have h₁ := (h.box.data.radial hb).trans h₀
  have h₂ := (h.box.data.error hb).trans h₀
  rw [norm_sub_rev] at h₂
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h.main)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (S.D.p:ℝ)+1)
  conv_lhs at h₄ =>
    lhs
    rw [← abs_of_nonneg (by positivity : 0 ≤ (S.D.p:ℝ)+1),← Real.norm_eq_abs]
  rw [← norm_smul,smul_sub] at h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₄).trans_eq ?_)
  unfold radialCost
  ring

theorem displacement :
    ‖S.variation e d x - (S.j e d x / S.m e d x) • S.y e d x‖ ≤
      2*C * (S.m e d x^S.D.p * S.j e d x) := by
  have hm := h.m
  have hj := h.j
  have he : S.variation e d x - (S.j e d x / S.m e d x) • S.y e d x =
      S.z₁ e d x - (S.j e d x / S.m e d x) • S.z e d x := by
    rw [z₁,z,smul_sub,smul_smul,div_mul_cancel₀ _ hm.ne']
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hj hm)]
  refine (add_le_add h.sharp.vari (mul_le_mul_of_nonneg_left h.sharp.col
    (div_pos hj hm).le)).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring


theorem current : ‖S.D.current x e (S.y e d x)‖ ≤ K * 2^S.D.p * S.m e d x := by
  have hk := h.box.pos
  have h₁ := (h.box.data.slope.value h.box.order (h.size.trans h.ball)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.size _) hk.le)
  rw [mul_pow,← mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h.power (by positivity))

theorem tangent :
    ‖S.tangentSource e d x - (((S.D.p:ℝ)+1)*(S.m e d x^S.D.p * S.j e d x)) •
        S.leading e x‖ ≤ tangentCost K C S.D.p * (S.m e d x^(S.D.p+1) * S.j e d x) := by
  let B := S.D.current x e (S.y e d x)
  let q := S.j e d x / S.m e d x
  have hm := h.m
  have hj := h.j
  have hk := h.box.pos
  have hq : 0 < q := div_pos hj hm
  have h₁ := (B.le_opNorm (S.variation e d x - q • S.y e d x)).trans
    (mul_le_mul h.current h.displacement (norm_nonneg _) (by positivity))
  rw [map_sub,map_smul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h.radial hq.le
  conv_lhs at h₂ =>
    lhs
    rw [← abs_of_pos hq,← Real.norm_eq_abs]
  rw [← norm_smul,smul_sub,smul_smul q,smul_smul,
    show q*((S.D.p:ℝ)+1)*S.m e d x^(S.D.p+1) =
      ((S.D.p:ℝ)+1)*(S.m e d x^S.D.p*S.j e d x) by
        unfold q
        rw [pow_succ]
        field_simp] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold tangentCost q
  rw [pow_succ _ (S.D.p+1),pow_succ]
  field_simp
end Shape
end Shot
end ReturnLaws
