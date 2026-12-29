module

public import Statement
public import Proofs.TerminalIncoming

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform choice of terminal bounds from the strict secondary budget -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

theorem EndFrame.proj (h : P.EndFrame γ e M) (y : Vec n) :
    ‖P.proj y‖ ≤ (1+M)*‖y‖ := by
  apply (norm_sub_le y _).trans
  rw [norm_smul,Real.norm_eq_abs,(h.side.spectral h.side.u_mem).2.2,mul_one,add_mul,one_mul]
  exact add_le_add le_rfl (h.row_size h.side.u_mem y)

theorem inverse_initial (P : Passage n d m) (e χ : ℝ) :
    P.inverseWeight e χ P.u = slack χ e * Real.exp (-P.action e P.u / e) := by
  rw [inverseWeight,logWeight,intervalIntegral.integral_same,add_zero,slack,← Real.exp_add]
  congr 1
  ring

theorem EndFrame.initial (h : P.EndFrame γ e M)
    (hz : ‖weighted e (P.action e) Y P.u‖ ≤ Real.exp ((χ/2)/e))
    (hs : M*(1+M)*slack (χ/2) e < 1/8) :
    M*‖P.profile e χ (P.remainderCol Y) P.u‖ ≤ 1/8 := by
  rw [profile_norm]
  have h₁ : ‖P.remainderCol Y P.u‖ ≤ (1+M)*‖Y P.u‖ := h.proj _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (P.inverse_pos ..).le) h.pos.le)
  rw [inverse_initial]
  rw [weighted_norm] at hz
  have h₂ : slack χ e * Real.exp ((χ/2)/e) = slack (χ/2) e := by
    rw [slack,slack,← Real.exp_add]
    congr 1
    ring
  have hm := h.pos
  apply le_trans _ hs.le
  rw [← h₂]
  linarith only [mul_le_mul_of_nonneg_left hz
    (mul_nonneg (by positivity : 0 ≤ M*(1+M)) (slack_pos χ e).le)]

theorem Rate.weight (h : P.Rate e (ζ/2)) (he : 0 < e) (hu : P.u ∈ Icc P.a P.v)
    (hb : P.Budget χ ζ) (hξ : ξ ≤ ζ/2) (ht : t ∈ Icc P.u P.v) :
    P.weight e χ t ≤ slack ξ e := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ he.le
  linarith only [(abs_le.mp (h.action_close hu)).2,hb _ ht,hξ]

theorem Plant.boxes_of (R : Plant K D γ ρ)
    (hn : Small fun e => ∀ i ∈ K, let P := D i
      ‖(P.incoming δ e).w P.u - P.w₀‖ ≤ 2*e)
    (hu : ∀ η > 0, Small fun e => ∀ i ∈ K, let P := D i
      ‖weighted e (P.action e) (P.incoming δ e).y P.u‖ ≤ Real.exp (η/e))
    (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ) :
    Small fun ξ => ∀ᶠ M in atTop, Small fun e => ∀ i ∈ K, R.EndBox i δ e χ (slack ξ e) M := by
  obtain ⟨hc,ζ,hζ,hb⟩ := hχ
  filter_upwards [Ioo_mem_nhdsGT (half_pos hζ)] with ξ hξ
  filter_upwards [R.end_frame ha,R.bounds,eventually_ge_atTop 2] with M hM hL hm
  have hp : Tendsto (Plant.price M) (𝓝[>] 0) (𝓝 0) := by
    unfold Plant.price
    simpa only [mul_zero] using ScaleLimit.id_zero.const_mul (M*(M+1)+M)
  filter_upwards [hM,hn,hu _ (half_pos hc),
    R.base.norms (half_pos hζ),EndFrame.loss_small M γ hp (by norm_num : (0:ℝ) < 1/16),
    ScaleLimit.mul_small (M+1) R.radius,ScaleLimit.linear hξ.1 (2*M*M),
    ScaleLimit.mul_small 2 one_pos,slack_small (half_pos hc) (M*(1+M)) (by norm_num : (0:ℝ) < 1/8)]
    with e hf hw hy he hl hu hk ht hq i hi
  have h₀ := hf _ hi
  have hv := (ha i hi).entry
  refine ⟨hi,h₀,hL,hu,fun _ hs => ?_,hk,ht.le,hl.le,?_,h₀.initial (hy i hi) hq⟩
  · exact (he i hi).weight h₀.step.1 ⟨hv.au.le,hv.uv⟩ (hb _ hi) hξ.2.le hs
  exact (hw i hi).trans (mul_le_mul_of_nonneg_right hm h₀.step.1.le)

namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

include Z in
theorem boxes (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ) (hd : Small (F.Inward δ))
    (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ) :
    Small fun ξ => ∀ᶠ M in atTop, Small fun e => ∀ i ∈ K, R.EndBox i δ e χ (slack ξ e) M := by
  exact R.boxes_of (F.u_near Z hr hx hδ hd) (fun _ hη => F.u_subexp Z hr hx hδ hd hη) ha hχ

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
