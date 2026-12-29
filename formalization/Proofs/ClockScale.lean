module

public import Statement
public import Proofs.ClockQuadratic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Contact scales and normalizations for higher feedback -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

def point (S : Shot s) (e u : ℝ) := S.D.X (S.w e*u)
def jac (S : Shot s) (e u : ℝ) := deriv S.D.X (S.w e*u)
def innerExp (S : Shot s) (u : ℝ) := Real.exp (S.D.α*u^S.D.n)
def profile (S : Shot s) (J u : ℝ) :=
  S.innerExp u / ((S.D.p:ℝ)*S.D.c*(J-S.J u))^(1/(S.D.p:ℝ))
def branchModel (S : Shot s) (u : ℝ) :=
  ((S.D.n:ℝ)*|S.D.α|/S.D.c)^(1/(S.D.p:ℝ)) * (max u 0)^S.power
def innerAmplitude (S : Shot s) (e d u : ℝ) := S.m e d (S.point e u)/S.height e

theorem volume_scale (S : Shot s) (he : 0 < e) :
    S.w e ^ (1+S.power) = S.w e * S.height e := by
  rw [S.height_w he,Real.rpow_add (S.w_pos he),Real.rpow_one]

namespace Stage
variable (h : S.Stage)
include h

theorem height_null : Tendsto S.height (𝓝[>] 0) (𝓝 0) := by
  have hh := h.w_tendsto.rpow_const (.inr h.power_pos.le)
  rw [Real.zero_rpow h.power_pos.ne'] at hh
  exact hh.congr' (ScaleLimit.pos.mono fun _ he => (S.height_w he).symm)

theorem eps_eq (he : 0 < e) : S.w e * (S.height e)^S.D.p = e := by
  rw [S.height_w he,h.power_mul (S.w_pos he).le,← pow_succ',h.succ,h.w_pow he]

theorem normalize (he : 0 < e) :
    e / S.w e ^ (1+S.power) = S.height e^(S.D.p-1) := by
  rw [S.volume_scale he,div_eq_iff (mul_pos (S.w_pos he) (S.height_pos he)).ne',mul_left_comm,
    ← pow_succ,Nat.sub_add_cancel h.p_pos,h.eps_eq he]

theorem higher_null (hp : 1 < S.D.p) :
    Tendsto (fun e => e / S.w e ^ (1+S.power)) (𝓝[>] 0) (𝓝 0) := by
  have hh := h.height_null.pow (S.D.p-1)
  rw [zero_pow (by omega : S.D.p-1 ≠ 0)] at hh
  exact hh.congr' (ScaleLimit.pos.mono fun _ he => (h.normalize he).symm)

theorem scaled_null (u : ℝ) : Tendsto (fun e => S.w e*u) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_mul] using h.w_tendsto.mul_const u

theorem scaled_inside (u : ℝ) : Small fun e => S.w e*u ∈ Icc (-S.T₁) S.T₁ :=
  (h.scaled_null u).eventually (Icc_mem_nhds (neg_lt_zero.mpr h.length) h.length)

theorem point_limit (u : ℝ) : Tendsto (fun e => S.point e u) (𝓝[>] 0) (𝓝 S.D.P.b) :=
  h.X_tendsto.comp (h.scaled_null u)

theorem jac_limit (u : ℝ) : Tendsto (fun e => S.jac e u) (𝓝[>] 0) (𝓝 1) := by
  have hh := (cd_deriv (h.coord.1.at_point h.zero_in) (m := 0) (by simp)).continuousAt.tendsto
  rw [h.coord.2.2.1] at hh
  exact hh.comp (h.scaled_null u)

theorem jac_bound : ∃ N > 0, ∀ t ∈ Icc (-S.T₁) S.T₁, |deriv S.D.X t| ≤ N := by
  have hc : ContinuousOn (deriv S.D.X) (Icc (-S.T₁) S.T₁) :=
    fun _ ht => (cd_deriv (h.coord.1.at_point ht) (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨N,hh⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max 1 N,lt_max_of_lt_left one_pos,fun t ht => (hh _ ht).trans (le_max_right _ _)⟩


theorem inner_partial (z : ℝ) : IntegrableOn S.innerExp (Iic z) := by
  have hh : IntegrableOn (fun x : ℝ => Real.exp (-|S.D.α| * x^S.D.n)) (Ioi 0) := by
    simpa only [Real.rpow_zero,one_mul,Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0) h.n_cast
        (abs_pos.mpr h.α_ne)
  have ht : IntegrableOn (fun x => S.innerExp (-x)) (Ici (-(0:ℝ))) := by
    have heq (x : ℝ) : S.innerExp (-x) = Real.exp (-|S.D.α| * x^S.D.n) := by
      rw [innerExp,show -x = -1*x by ring,mul_pow,← mul_assoc,mul_comm S.D.α,h.neg_sign]
    simp_rw [heq,neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hh
  have hz : IntegrableOn S.innerExp (Iic 0) := by simpa only [neg_neg] using ht.comp_neg_Iic
  have hc : Continuous S.innerExp := by unfold innerExp; fun_prop
  exact (hz.union (hc.integrableOn_Icc (a := 0) (b := z))).mono_set
    (fun x hx => (le_total x 0).imp_right fun h₀ => ⟨h₀,hx⟩)

theorem R_inner {ε₀ : ℕ → ℝ} (he : NullSeq ε₀) (u : ℝ) :
    Tendsto (fun i => S.D.P.R S.D.n (ε₀ i) (S.w (ε₀ i)*u)) atTop (𝓝 1) := by
  have hh := (h.regular.R_close h.admissible.controlled h.coord h.zero_in 0).limit
  have ht := hh.comp (he.prodMk ((h.scaled_null u).comp he))
  rw [Contact.reference,show S.D.P.X S.D.n 0 = _ from h.coord.2.1,intervalIntegral.integral_same,Real.exp_zero] at ht
  exact ht

end Stage

theorem Ray.inner_size (hr : S.Ray e C) (hs : S.Stage) (he : 0 < e)
    (hd : 0 < d) (hu : S.w e*u ∈ Icc (-S.T₁) S.T₁) :
    S.M e d (S.point e u)/S.height e =
      S.scaledHeight e d*S.D.P.R S.D.n e (S.w e*u)*S.innerExp u := by
  rw [point,(hr.size hu hd).2,mul_pow,hs.w_pow he,mul_left_comm S.D.α,
    mul_div_cancel_left₀ _ he.ne',scaledHeight,innerExp]
  ring

end Shot
end ReturnLaws
