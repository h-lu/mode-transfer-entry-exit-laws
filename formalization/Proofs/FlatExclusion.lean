module

public import Statement
public import Proofs.FlatIncident
public import Proofs.FlatCurrentZero
public import Proofs.ReturnRoom

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Flat amplitude implies strict exclusion through every fixed logarithmic delay -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i

theorem _root_.ReturnLaws.Passage.Ramp.flat_wave {A : ℝ}
    (h : P.Ramp δ e M) (ha : P.Admissible γ) (hr : P.Rate e η)
    (hb : b ∈ Icc P.u P.v) (hz : P.action e b = 0)
    (hc : 0 < C) (hl : 1 ≤ logScale e)
    (ht : b+C*e*logScale e ∈ Icc P.u P.v)
    (hA : A ≠ 0) (hf : |A| ≤ e^(M*(C+1)+1)) :
    P.wave δ e (costReal e A) (b+C*e*logScale e) ≤ e := by
  let t := b+C*e*logScale e
  have he := h.step
  have hm := h.pos
  have hp := one_pos.trans_le hl
  have hs := (h.action_limit ha hr).dist ht hb
  rw [hz,sub_zero,Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos (by positivity : 0 < C*e*logScale e)] at hs
  have hv : P.pivot δ e t / e ≤ M*(C+1)*logScale e := by
    apply (div_le_iff₀ he).mpr
    have hx := (abs_le.mp (h.change _ ht)).2
    unfold t
    linarith only [(abs_le.mp hs).2,hx,le_mul_of_one_le_right (mul_pos hm he).le hl]
  have h₀ : Real.exp (P.pivot δ e t/e) ≤ e^(-(M*(C+1))) := by
    rw [Real.rpow_def_of_pos he,Real.exp_le_exp]
    exact hv.trans_eq (by rw [logScale_eq]; ring)
  rw [wave,costReal,neg_mul,sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ he.ne',
    Real.exp_add,Real.exp_log (abs_pos.mpr hA)]
  exact (mul_le_mul h₀ hf (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add he,show -(M*(C+1))+(M*(C+1)+1) = 1 by ring,Real.rpow_one])

namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

include Z in
theorem flat_delay (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r)
    (hi : i ∈ K) (hf : Flat fun e => (D i).amp δ e χ) :
    (D i).FlatDelay δ := by
  intro C hc tol ht
  obtain ⟨M,⟨hM,hg⟩,hm⟩ := (((F.courses Z hr hx hδ hd ha hχ hb).and
    (Gauge.propagation hδ (hr.stop hx) ha)).and (eventually_gt_atTop (0:ℝ))).exists
  have hside := ha i hi
  have hμ := half_pos (sub_pos.mpr hside.bv)
  obtain ⟨η,hη,h₀⟩ := (ScaleLimit.pos.and
    (ScaleLimit.mul_small M (lt_min ht (lt_min (sub_pos.mpr hside.ub) hμ)))).exists
  obtain ⟨h₁,h₂,h₃⟩ := (show M*η < tol ∧ M*η < (D i).b-(D i).u ∧ M*η < ((D i).v-(D i).b)/2 by
    simpa only [lt_min_iff] using h₀)
  have htime : Tendsto (fun e => C*e*logScale e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,← mul_assoc] using Shot.log_size.const_mul C
  filter_upwards [hM,hg,R.base.norms hη,hf.powers (M*(C+1)+1),
    room M hδ.1 (hδ.2.1.trans_le H.sub) hsmall,htime.eventually_lt_const hμ,
    logScale_tendsto.eventually (eventually_ge_atTop 1),Ioo_mem_nhdsGT (by have := hδ.1; positivity : 0 < δ/4)]
    with e he hp hr₀ hf₀ he' hw hl hε
  have h := (hp i hi).toRamp
  obtain ⟨b,hb₀,hz,hu,hv⟩ := h.current_zero hside (hr₀ _ hi) h₂ (h₃.trans (half_lt_self (sub_pos.mpr hside.bv)))
  have hs : b+C*e*logScale e < (D i).v := by linarith only [(abs_le.mp hv).2,h₃,hw]
  have hx' : b+C*e*logScale e ∈ Icc (D i).u (D i).v :=
    ⟨hb₀.1.le.trans (le_add_of_nonneg_right (by have := hε.1; positivity)),hs.le⟩
  refine ⟨b,hb₀,hz,hu,hv.trans_lt h₁,hs,(he _ hi).exclude hi he' hx' (fun hA => ?_)⟩
  rw [Real.norm_eq_abs] at hf₀
  exact (h.flat_wave hside (hr₀ _ hi) (Ioo_subset_Icc_self hb₀) hz hc hl hx' hA hf₀).trans hε.2.le

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
