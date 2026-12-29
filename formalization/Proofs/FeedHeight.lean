module

public import Statement
public import Proofs.FeedAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transmission, control and height in the original physical variables -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {B : Contact n} {j k : ℕ} {A : ℝ → ℝ}

theorem IncomingMatch.transmit (h : P.IncomingMatch X δ j) (hb : P.Fits B)
    (hr : (P.feed B δ).Regular k) (ha : Small fun e => P.currentK X δ j e ≠ 0)
    (hl : Tendsto (fun e => e*Real.log |P.currentK X δ j e|) (𝓝[>] 0) (𝓝 0)) :
    let T := P.feed B δ
    let A := P.fed (P.currentK X δ j)
    ∃ L > 0, Small fun e => ‖T.Z e T.u - A e • T.r T.u‖ ≤ L*e*|A e| := by
  obtain ⟨C,hC,ξ,hξ,hm⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hr.linear,hm,subexp_absorb ha hl hξ] with e he ht hs
  let k := P.currentK X δ j e
  let w := weighted e (P.action e) (P.incoming δ e).y P.u
  have hx : (P.feed B δ).r (P.feed B δ).u = P.r P.u := hb.2.2.2
  have hg : ‖w - k • P.r P.u‖ ≤ 2*C*e*|k| := by
    apply ht.trans
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hC.le)
    unfold k
    exact le_of_eq (by ring)
  rw [hb.start he,hx,fed,← smul_smul,← smul_sub,norm_smul,abs_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le,abs_of_pos (Real.exp_pos _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le

theorem Base.incoming_height (h : Base K D γ) (hi : i ∈ K) (hδ : 0 < δ)
    (hm : (D i).IncomingMatch X δ j) (hr : B.Regular k) (hb : (D i).Fits B) :
    (D i).IncomingHeight B X δ j := by
  let P := D i
  let T := P.feed B δ
  let U := P.currentK X δ j
  let A := P.fed U
  have ht : T.Regular k := hr
  intro ha hl
  obtain ⟨hA,hn⟩ := h.fed_log hi ha hl
  obtain ⟨C,hC,hz⟩ := hm.transmit hb ht ha hl
  obtain ⟨L,hL,hx⟩ := ht.divided_transfer hC hA hz
  have hp := T.scale_pos T.b
  let M := max C (L/T.flowScale T.b)
  refine ⟨ht.tests hA hn hx,M,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [ht.linear,hA,hz,hx,ScaleLimit.pos] with e he he₀ hw hv he'
  have hb' : T.r T.u = P.r P.u := hb.2.2.2
  have hp' := abs_pos.mpr he₀
  change T.Linear e ∧ A e ≠ 0 ∧
    0 < (|U e| / δ) * Real.exp (P.adjust e + ∫ x in T.u..T.b, T.transport x) ∧
    ‖T.Z e T.u - A e • P.r P.u‖ ≤ M*e*|A e| ∧
    |T.height δ e / ((|U e| / δ) *
      Real.exp (P.adjust e + ∫ x in T.u..T.b, T.transport x)) - 1| ≤ M*e
  rw [← P.fed_scale U T δ e,← hb']
  refine ⟨he,he₀,mul_pos (div_pos hp' hδ) hp,?_,?_⟩
  · exact hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) he'.le) hp'.le)
  exact (ht.height_transfer he₀ hδ (hv T.b ht.center)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) he'.le)

end Passage
end ReturnLaws
