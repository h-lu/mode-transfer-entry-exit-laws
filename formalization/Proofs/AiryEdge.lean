module

public import Statement
public import Proofs.AiryPerturb

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint control and the leading vectors of the two columns -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

structure Edge (S : Side a b 𝒦) (i : (Member a b 𝒦)) (M x : ℝ) : Prop where
  control : S.Control i M
  mem : x ∈ S.span i
  floor : 1 ≤ M*fourth (S.zeta i x)

theorem Control.start (hc : S.Control i M) : S.Edge i M (S.start i) :=
  ⟨hc,S.first i,hc.left⟩

theorem Control.stop (hc : S.Control i M) : S.Edge i M (S.stop i) :=
  ⟨hc,S.last i,hc.right⟩

def principal (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (L : ℕ → ℝ → ℝ → ℝ) (x : ℝ) :=
  let z := S.zeta i x
  let q := fourth (i.Q x)
  planeVec (q⁻¹ * L 0 z (fourth z / h)) (S.σ*q * L 1 z (fourth z / h))

def endCap (M : ℝ) := frameCost M*(M*M) + (M*M+M)

theorem endCap_pos (hm : 0 < M) : 0 < endCap M := by
  have hf := frameCost_pos hm
  unfold endCap
  positivity

namespace Edge
variable {Y L : ℕ → ℝ → ℝ → ℝ} (e : S.Edge i M x)
include e

theorem zpos : 0 < fourth (S.zeta i x) := by
  have hf := e.floor
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hf) e.control.pos.le

theorem nz : S.zeta i x ≠ 0 := by
  intro h
  have hz := e.zpos
  simp [h] at hz

theorem qpos : 0 < fourth (i.Q x) := by
  have hz := e.zpos
  rw [fourth_zeta e.mem] at hz
  exact pos_of_mul_pos_right hz (pref_pos e.mem).le

theorem zinv : (fourth (S.zeta i x))⁻¹ ≤ M := by
  rw [← one_div,div_le_iff₀ e.zpos]
  exact e.floor

theorem zcap : fourth (S.zeta i x) ≤ M*M := by
  rw [fourth_zeta e.mem]
  exact mul_le_mul (e.control.cap x e.mem) (e.control.q x e.mem) e.qpos.le e.control.pos.le

theorem qinv : (fourth (i.Q x))⁻¹ ≤ M*M := by
  have ht := e.floor
  rw [fourth_zeta e.mem,← mul_assoc] at ht
  rw [← one_div,div_le_iff₀ e.qpos]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (e.control.cap x e.mem) e.control.pos.le) e.qpos.le)

theorem envelope_bound (hh : 0 < h) : envelope i.Q h x ≤ M*M :=
  ((inv_le_inv₀ (add_pos e.qpos hh) e.qpos).mpr (le_add_of_nonneg_right hh.le)).trans e.qinv

theorem frame_bound (hy : Y = colA ∨ Y = colB) (hh : 0 < h) (hu : h ≤ 1) :
    ‖S.frameCol i h Y x‖ ≤ endCap M := by
  have hm := e.control.pos
  exact (e.control.frame hy hh hu e.mem).trans
    ((mul_le_mul_of_nonneg_left (e.envelope_bound hh) (frameCost_pos hm).le).trans
      (le_add_of_nonneg_right (by positivity)))

theorem principal_bound (hl : L = leadA ∨ L = leadB) (h : ℝ) :
    ‖S.principal i h L x‖ ≤ endCap M := by
  have hb (n : ℕ) : |L n (S.zeta i x) (fourth (S.zeta i x)/h)| ≤ 1 := by
    rcases hl with rfl|rfl
    · exact (leads _ _ _).1
    · exact (leads _ _ _).2
  have hm := e.control.pos
  have hf := frameCost_pos hm
  unfold principal
  apply (planeVec_bound _ _).trans
  rw [abs_mul,abs_of_pos (inv_pos.mpr e.qpos),abs_mul,abs_mul,S.abs_sign,one_mul,
    abs_of_pos e.qpos]
  exact (add_le_add ((mul_le_of_le_one_right (inv_pos.mpr e.qpos).le (hb 0)).trans e.qinv)
    ((mul_le_of_le_one_right e.qpos.le (hb 1)).trans (e.control.q x e.mem))).trans
    (le_add_of_nonneg_left (by positivity))

theorem leading_error {n : ℕ} (hn : n ≤ 1)
    (hy : Y = colA ∧ L = leadA ∨ Y = colB ∧ L = leadB) (hh : 0 < h) :
    let z := S.zeta i x
    let r := fourth z
    |Y n h z - amp n r * L n z (r/h)| ≤ amp n r * (expense n * (h*M)^6) := by
  have he := scaled_error hn hh e.nz
  have hz := e.zpos
  have hp := expense_pos n
  have hr : 0 < amp n (fourth (S.zeta i x)) := by unfold amp; positivity
  have hv : h / fourth (S.zeta i x) ≤ h*M := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left e.zinv hh.le
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he.1.trans (by gcongr)
  · exact he.2.trans (by gcongr)
end Edge

end Side

end Airy
end ReturnLaws
