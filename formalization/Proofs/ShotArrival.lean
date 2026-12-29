module

public import Statement
public import Proofs.ShotEarly

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Relative entrance accuracy in the transported splitting -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem reference_test (hl : S.D.P.Line e x) (d : ℝ) :
    S.D.P.dual e x (S.reference e d x) = S.M e d x := by
  rw [reference,← M_unit hl,map_smul,hl.pair,smul_eq_mul,mul_one]

theorem relative_bound (hb : S.D.Box e x r K L) (hp : 0 < S.M e d x) :
    |S.m e d x / S.M e d x - 1| + |S.j e d x / S.M e d x - 1| ≤
      K * S.error e d x / S.scaledM e d x := by
  have hm : |S.m e d x - S.M e d x| ≤ K * ‖S.err e d x‖ := by
    simpa only [err,map_sub,reference_test hb.line,m] using hb.test (S.err e d x)
  have hj : |S.j e d x - S.M e d x| ≤ K * ‖S.err₁ e d x‖ := by
    simpa only [err₁,map_sub,reference_test hb.line,j] using hb.test (S.err₁ e d x)
  have hi := S.D.P.inverse_pos e x
  rw [div_sub_one hp.ne',div_sub_one hp.ne',abs_div,abs_div,abs_of_pos hp,← add_div,
    error,scaledM,mul_left_comm K,mul_div_mul_left _ _ hi.ne']
  exact div_le_div_of_nonneg_right ((add_le_add hm hj).trans_eq (mul_add _ _ _).symm) hp.le

namespace Approach
variable (h : S.Approach e d b R Q A ξ)
include h

theorem size (hx : x ∈ Icc S.start b) :
    ‖S.y e d x‖ ≤ 2*S.M e d x ∧ ‖S.variation e d x‖ ≤ 2*S.M e d x :=
  (h.early x hx).controls h.journey.dlin h.height (h.error_bound hx).le

theorem safe (F : S.Model e) : F.Safe d b :=
  ⟨h.span,fun _ hx => (h.path _ hx).le⟩

theorem valid (F : S.Model e) (hx : x ∈ Icc S.start b) : F.Valid d x :=
  (h.safe F).valid.mono (Icc_subset_uIcc hx)

theorem radius_bound (hx : x ∈ Icc S.start b) : ‖S.y e d x‖ ≤ S.δ :=
  (h.size hx).1.trans ((mul_le_mul_of_nonneg_left ((h.early _ hx).small h.journey.pos)
    (by norm_num)).trans h.radius.le)

theorem relative (hx : x ∈ Icc S.start b) (hb : S.D.Box e x r K L)
    (hm : Real.exp (-(ξ/2)/e) ≤ S.scaledM e d x) :
    |S.m e d x / S.M e d x - 1| + |S.j e d x / S.M e d x - 1| ≤
      K * Real.exp (-(ξ/2)/e) := by
  have he := h.journey.pos
  have hk := hb.pos
  apply (relative_bound hb ((h.early _ hx).pos he)).trans
  apply (div_le_iff₀ ((Real.exp_pos _).trans_le hm)).mpr
  apply (mul_le_mul_of_nonneg_left (h.error_bound hx).le hk.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K * Real.exp (-(ξ/2)/e)))
  rw [mul_assoc,← Real.exp_add,← add_div,← neg_add,add_halves]

end Approach


theorem close_half (hM : 0 < M) (h : |x/M-1|+|y/M-1| ≤ 1/2) :
    M ≤ 2*x ∧ M ≤ 2*y := by
  have aux (z : ℝ) (hz : |z/M-1| ≤ 1/2) : M ≤ 2*z := by
    have hh : 1/2 ≤ z/M := by linarith only [(abs_le.mp hz).1]
    linarith only [(le_div_iff₀ hM).mp hh]
  exact ⟨aux x (by linarith only [h,abs_nonneg (y/M-1)]),
    aux y (by linarith only [h,abs_nonneg (x/M-1)])⟩

theorem Approach.arrival (h : S.Approach e d S.left R Q A ξ)
    (hu : S.fromU = true) (hb : S.D.Box e S.left r K L) (hξ : 0 < ξ)
    (hm : Real.exp (-(ξ/2)/e) ≤ S.scaledM e d S.left) :
    S.Entrance e d K (ξ/2) := by
  have hs := h.journey.stage
  have hx := right_mem_Icc.mpr h.span.1
  refine ⟨h.no_hit (left_mem_Icc.mpr hs.endpoints) rfl,
    h.relative hx hb hm,by simp [hu],?_⟩
  intro _ x ht
  change S.error e d x ≤ _
  apply (h.error_bound ht).le.trans
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le hb.large)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) h.journey.pos.le)

def allowanceCost (K L : ℝ) (p : ℕ) := 2*thickness K L 1 p * 2^(p+1)

theorem allowanceCost_pos (hk : 0 < K) (hl : 0 < L) (p : ℕ) : 0 < allowanceCost K L p := by
  have := thickness_pos hk hl zero_le_one p
  unfold allowanceCost
  positivity

theorem sharp_of_relative (hK : 0 < K) (hL : 0 < L) (hM : 0 < S.M e d x)
    (hr : |S.m e d x / S.M e d x - 1| + |S.j e d x / S.M e d x - 1| ≤ 1/2)
    (hz : ‖S.z e d x‖ ≤ 2*thickness K L 1 S.D.p * (S.M e d x)^(S.D.p+1))
    (hz' : ‖S.z₁ e d x‖ ≤ 2*thickness K L 1 S.D.p * (S.M e d x)^(S.D.p+1)) :
    S.Sharp e d x (allowanceCost K L S.D.p) := by
  obtain ⟨h₁,h₂⟩ := close_half hM hr
  have hm : 0 < S.m e d x := by linarith
  have hj : 0 < S.j e d x := by linarith
  have hc := thickness_pos hK hL zero_le_one S.D.p
  refine ⟨hm,hj,hz.trans ?_,hz'.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le h₁ _) (by positivity)).trans_eq
    rw [mul_pow,allowanceCost,mul_assoc (2*_)]
  rw [pow_succ]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hM.le h₁ _) h₂ hM.le (by positivity)) (by positivity)).trans_eq
  rw [mul_pow,allowanceCost,pow_succ]
  ring

end Shot
end ReturnLaws
