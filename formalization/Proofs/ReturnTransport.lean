module

public import Statement
public import Proofs.ReturnPhase

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform transport with the full terminal phase -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

open Arc

theorem carry_chain (hc : ContinuousOn (P.transport δ) (Icc P.u P.v))
    (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) :
    P.carry δ s * P.scalar δ t s = P.carry δ t := by
  have hu := left_mem_Icc.mpr (hs.1.trans hs.2)
  rw [carry,scalar,carry,← Real.exp_add,intervalIntegral.integral_add_adjacent_intervals
    (hc.mono (uIcc_subset_Icc hu hs)).intervalIntegrable
    (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable]

theorem wave_eq (P : Passage n d m) (δ z x : ℝ) (he : 0 < e) :
    P.wave δ e z x = Real.exp ((P.action e x-z)/e) * P.carry δ x := by
  rw [wave,pivot,add_sub_right_comm,add_div,mul_div_cancel_left₀ _ he.ne',Real.exp_add]
  rfl

theorem Ramp.ratio (h : P.Ramp δ e M) (hc : ContinuousOn (P.transport δ) (Icc P.u P.v))
    (z : ℝ) (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) :
    P.wave δ e z s = (P.wave δ e z t * (P.scalar δ t s)⁻¹) *
      Real.exp (-(∫ x in s..t, P.lam x)/e) := by
  rw [P.wave_eq _ _ _ h.step,P.wave_eq _ _ _ h.step,← carry_chain hc hs ht,
    mul_assoc _ (P.carry δ s * P.scalar δ t s),mul_inv_cancel_right₀ (P.scalar_pos δ t s).ne',
    mul_right_comm _ (P.carry δ s),← Real.exp_add,← h.diff _ hs _ ht,← add_div]
  ring_nf

structure Propagation (P : Passage n d m) (X : ℝ → ℝ) (δ e M : ℝ) : Prop
    extends P.Ramp δ e M where
  kernel : ∀ z, OnPairs P.u P.v fun s t =>
    ‖evol (P.A X δ e) e t s‖ * P.wave δ e z s ≤ M*P.wave δ e z t
  leading : ∀ z, ∀ t ∈ Icc P.u P.v,
    ‖evol (P.A X δ e) e t P.u (P.wave δ e z P.u • P.r P.u) -
      P.wave δ e z t • P.r t‖ ≤ M*e*P.wave δ e z t

namespace LinearStage
variable (h : P.LinearStage X δ e M r) (ha : P.Admissible γ)
include h ha

theorem on_final : ContinuousOn (P.transport δ) (Icc P.u P.v) :=
  (ha.entry.transport_cont h.data.corr).mono ha.entry.finish

theorem ramp (hr : P.Rate e η) (hN : M ≤ N) (h₁ : 2*M^2 ≤ N) (h₂ : 2*M^2*M ≤ N)
    (hl : ∀ t ∈ Icc P.u P.v, 2 ≤ N*P.lam t ∧ |P.lam t| ≤ N)
    (he : N*(2*M^2)*e ≤ 1) : P.Ramp δ e N := by
  have hn := h.data.pos.trans_le hN
  have hv := h.data.small.1
  have hw : P.v-P.u ≤ M := (sub_le_sub_left ha.entry.au.le _).trans h.data.size
  obtain ⟨J,hj,_,_,_,hc⟩ := h.piece ha.uv ha.entry.finish
  have hd (t) (ht : t ∈ Icc P.u P.v) : |P.transport δ t| ≤ 2*M^2 := by
    rw [← hc]
    exact hj.bounds.transport h.data ht
  refine ⟨h.data.large.trans hN,hv,hw.trans hN,?_,?_,fun _ ht => (hd _ ht).trans h₁,
    fun _ ht => ⟨one_le_two.trans (hl _ ht).1,(hl _ ht).2⟩,?_,fun _ hs _ ht => hr.final_diff ha.entry hs ht⟩
  · intro t ht
    exact (hr.final_deriv ha.entry ht).add ((Volterra.primitive (h.on_final ha) ha.u_mem ht).const_mul e)
  · intro t ht
    unfold pace
    linarith only [(hl _ ht).1,he,mul_le_mul_of_nonneg_left (abs_le.mp (hd _ ht)).1 (mul_pos hn hv).le]
  intro t ht
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := P.u) (b := t)
    (C := 2*M^2) (f := P.transport δ) (by
      rw [uIoc_of_le ht.1]
      exact fun _ hu => (Real.norm_eq_abs _).trans_le (hd _ ⟨hu.1.le,hu.2.trans ht.2⟩))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb
  rw [pivot,add_sub_cancel_left,abs_mul,abs_of_pos hv,mul_comm e]
  exact mul_le_mul_of_nonneg_right (hb.trans ((mul_le_mul_of_nonneg_left
    ((sub_le_sub_right ht.2 _).trans hw) (by positivity)).trans h₂)) hv.le

theorem propagate (hr : P.Ramp δ e N) (h₁ : bound M * maxCarry M ≤ N)
    (h₂ : endCost M * maxCarry M ≤ N) : P.Propagation X δ e N := by
  have hc := h.on_final ha
  have hm := h.data.pos
  have he := hr.step
  refine ⟨hr,?_,?_⟩
  · intro z s hs t ht
    have ht' : t ∈ Icc P.u P.v := ⟨hs.1.trans ht.1,ht.2⟩
    have hsub := (Icc_subset_Icc hs.1 ht.2).trans ha.entry.finish
    have hb := h.uniform ht.1 hsub
    have hi := (h.scalars ht.1 hsub).2
    rw [plain,normEvol,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    rw [hr.ratio hc z hs ht']
    have hp := P.wave_pos δ e z t
    have hv := P.scalar_pos δ t s
    exact le_trans (le_of_eq (by ring) :
      _ ≤ (Real.exp (-(∫ x in s..t, P.lam x)/e) * ‖evol (P.A X δ e) e t s‖) *
         (P.scalar δ t s)⁻¹ * P.wave δ e z t)
      (mul_le_mul_of_nonneg_right ((mul_le_mul hb hi (by positivity) (positive hm).le).trans h₁) hp.le)
  intro z t ht
  have hs := (Icc_subset_Icc_right ht.2).trans ha.entry.finish
  have hh : ‖plain P X δ e t P.u (P.r P.u) - P.regularMap δ t P.u (P.r P.u)‖ ≤ endCost M*e := by
    rcases ht.1.eq_or_lt with hx|hx
    · subst t; rw [(h.diagonal (ha.entry.finish ha.u_mem)).2,sub_self,norm_zero]
      exact (mul_pos (cost_positive hm) he).le
    obtain ⟨J,hj,hv,_,hb,_⟩ := h.piece hx hs
    rw [← hv,← hb]
    exact hj.leading
  have hi := (h.scalars ht.1 hs).2
  let k := P.scalar δ t P.u
  have hk : 0 < k := P.scalar_pos ..
  have hp := P.wave_pos δ e z t
  have hl : P.regularMap δ t P.u (P.r P.u) = k • P.r t := by
    change k • P.l P.u (P.r P.u) • P.r t = _
    rw [(ha.spectral ha.u_mem).2.1.2.2,one_smul]
  have hw : evol (P.A X δ e) e t P.u (P.wave δ e z P.u • P.r P.u) =
      (P.wave δ e z t * k⁻¹) • plain P X δ e t P.u (P.r P.u) := by
    rw [map_smul,hr.ratio hc z ha.u_mem ht,plain,normEvol,smul_apply,smul_smul]
  have hu : (P.wave δ e z t * k⁻¹) • P.regularMap δ t P.u (P.r P.u) =
      P.wave δ e z t • P.r t := by
    rw [hl,smul_smul,mul_assoc,inv_mul_cancel₀ hk.ne',mul_one]
  rw [hw,← hu,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ P.wave δ e z t * k⁻¹)).trans
  calc
    _ = endCost M*k⁻¹*e*P.wave δ e z t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hi (cost_positive hm).le).trans h₂) he.le) hp.le

end LinearStage
end Passage
end ReturnLaws
