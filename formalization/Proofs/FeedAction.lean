module

public import Statement
public import Proofs.FeedTests
public import Proofs.CarryMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Changing the normalized amplitude at the contact join -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {B : Contact n} {j k : ℕ} {A : ℝ → ℝ}

theorem subexp_lower (ha : Small fun e => A e ≠ 0)
    (hl : Tendsto (fun e => e*Real.log |A e|) (𝓝[>] 0) (𝓝 0)) (hξ : 0 < ξ) :
    Small fun e => slack ξ e ≤ |A e| := by
  filter_upwards [ScaleLimit.pos,ha,hl.eventually (lt_mem_nhds (neg_lt_zero.mpr hξ))]
    with e he ht hh
  rw [slack,← Real.le_log_iff_exp_le (abs_pos.mpr ht),div_le_iff₀ he,mul_comm]
  exact hh.le

theorem subexp_absorb (ha : Small fun e => A e ≠ 0)
    (hl : Tendsto (fun e => e*Real.log |A e|) (𝓝[>] 0) (𝓝 0)) (hξ : 0 < ξ) :
    Small fun e => slack ξ e ≤ e * |A e| := by
  filter_upwards [subexp_lower ha hl (half_pos hξ),ScaleLimit.linear (half_pos hξ) 1]
    with e he hh
  rw [one_mul] at hh
  apply le_trans _ (mul_le_mul hh he (slack_pos _ _).le ((Real.exp_pos _).le.trans hh))
  rw [slack,slack,← Real.exp_add,← add_div,← neg_add,add_halves]

def adjust (P : Passage n d m) (e : ℝ) := (P.action e P.u - P.S P.u)/e

def fed (P : Passage n d m) (A : ℝ → ℝ) (e : ℝ) := Real.exp (P.adjust e) * A e

theorem Base.adjust_zero (h : Base K D γ) (hi : i ∈ K) :
    Tendsto (fun e => e*(D i).adjust e) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.norms (half_pos hε),ScaleLimit.pos] with e he he₀
  have hp := h.entry _ hi
  rw [adjust,mul_div_cancel₀ _ he₀.ne',Real.dist_eq,sub_zero]
  exact ((he i hi).action_close ⟨hp.au.le,hp.uv⟩).trans_lt (half_lt_self hε)

theorem Base.fed_log (h : Base K D γ) (hi : i ∈ K) (ha : Small fun e => A e ≠ 0)
    (hl : Tendsto (fun e => e*Real.log |A e|) (𝓝[>] 0) (𝓝 0)) :
    (Small fun e => (D i).fed A e ≠ 0) ∧
      Tendsto (fun e => e*Real.log |(D i).fed A e|) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨ha.mono (fun _ hh => mul_ne_zero (Real.exp_ne_zero _) hh),?_⟩
  have ht := (h.adjust_zero hi).add hl
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [ha] with e he
  rw [fed,abs_mul,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_ne_zero _)
    (abs_pos.mpr he).ne',Real.log_exp,mul_add]

theorem Fits.start (h : P.Fits B) (hl : (P.feed B δ).Linear e) :
    let D := P.feed B δ
    D.Z e D.u = Real.exp (P.adjust e) • weighted e (P.action e) (P.incoming δ e).y P.u := by
  intro D
  rw [Contact.Z,hl.2.1]
  change Real.exp (-B.S B.u/e) • (P.incoming δ e).y P.u = _
  rw [h.2.1,weighted,smul_smul,← Real.exp_add,adjust,← add_div]
  ring_nf

theorem fed_scale (P : Passage n d m) (A : ℝ → ℝ) (B : Contact n) (δ e : ℝ) :
    |P.fed A e| / δ * B.flowScale B.b =
      (|A e| / δ) * Real.exp (P.adjust e + ∫ x in B.u..B.b, B.transport x) := by
  rw [fed,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_add,Contact.flowScale]
  ring

end Passage
end ReturnLaws
