module

public import Statement
public import Proofs.AiryEdge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint error from scaled asymptotics and damping of the small term -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def edgeCost (M : ℝ) :=
  M*(M*(expense 0*M^6)) + (M*(c₀*M*(M*M)) + M*((M*M)*(expense 1*M^6)))

theorem edgeCost_pos (hm : 0 < M) : 0 < edgeCost M := by
  have he := expense_pos 0
  have hf := expense_pos 1
  have hg := c₀_pos
  unfold edgeCost
  positivity

namespace Edge
variable {Y L : ℕ → ℝ → ℝ → ℝ} (e : S.Edge i M x)
include e

theorem cancellation (h : ℝ) (L : ℕ → ℝ → ℝ → ℝ) :
    let z := S.zeta i x
    let r := fourth z
    S.principal i h L x = planeVec
      (S.pref i x * (amp 0 r * L 0 z (r/h)))
      (S.σ / S.pref i x * (amp 1 r * L 1 z (r/h))) := by
  have hp := pref_pos e.mem
  have hq := e.qpos
  simp only [principal,amp_zero,amp_one e.zpos]
  rw [fourth_zeta e.mem]
  congr 1 <;> field_simp

theorem frame_error (hy : Y = colA ∧ L = leadA ∨ Y = colB ∧ L = leadB) (hh : 0 < h) :
    ‖S.frameCol i h Y x - S.principal i h L x‖ ≤ edgeCost M*h^6 := by
  have hm := e.control.pos
  have hv := c₀_pos
  have he := expense_pos 0
  have hf := expense_pos 1
  have hc := e.control.column0 (hy.imp And.left And.left) hh e.mem
  have h0 := e.leading_error (by decide : 0 ≤ 1) hy hh
  have h1 := e.leading_error (by decide : 1 ≤ 1) hy hh
  simp only [amp_zero] at h0
  simp only [amp_one e.zpos] at h1
  rw [e.cancellation,amp_zero,amp_one e.zpos]
  unfold frameCol
  apply (planeVec_error _ _ _ _).trans
  rw [← mul_sub,add_sub_assoc,← mul_sub,abs_mul,abs_of_pos (pref_pos e.mem)]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hh _),abs_mul]
  have hp := e.control.cap x e.mem
  have hd := e.control.slope x e.mem
  have hk := e.control.coeff e.mem
  have ha := e.zinv
  have hb := e.zcap
  have hw := e.envelope_bound hh
  have hz := e.zpos
  have hr := envelope_pos i.Q hh x
  calc
    _ ≤ M*(M*(expense 0*(h*M)^6)) +
        (h^6*M*(c₀*M*(M*M)) + M*((M*M)*(expense 1*(h*M)^6))) := by
      have ha' := h0.trans (mul_le_mul_of_nonneg_right ha (by positivity))
      have hb' := h1.trans (mul_le_mul_of_nonneg_right hb (by positivity))
      have hc' := hc.trans (mul_le_mul_of_nonneg_left hw (by positivity))
      gcongr
    _ = _ := by unfold edgeCost; ring

theorem attenuated (hz : 0 < S.zeta i x) (hh : 0 < h) :
    |attenuation h (rise (S.zeta i x)) (-rise (S.zeta i x))| ≤ M^6*h^6 := by
  let v := rise (S.zeta i x)
  have hv : 1 ≤ M^6*(2*v) := by
    have hi := one_le_pow₀ e.floor (n := 6)
    rw [mul_pow] at hi
    unfold v rise
    rw [ite_eq_left hz.le,arc]
    linarith
  have ht := Real.add_one_le_exp (2*v/h^6)
  have hm := e.control.pos
  change |Real.exp ((-v-v)/h^6)| ≤ _
  rw [abs_of_pos (Real.exp_pos _),show (-v-v)/h^6 = -(2*v/h^6) by ring,
    Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ M^6*h^6*(2*v/h^6) := hv.trans_eq (by field_simp)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end Edge

end Side

end Airy
end ReturnLaws
