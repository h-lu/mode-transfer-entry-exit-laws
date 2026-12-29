module

public import Statement
public import Proofs.ReturnDecision
public import Proofs.ReturnProductCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Replacement for arbitrary eligible subfamilies with uniform logarithmic convergence -/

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
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

variable {tol dErr E : ℝ}

namespace Trial
variable {Z : R.Forward id} (h : Trial Z X i r M δ e χ)
include h

theorem perturbed (hv : (D i).Calibrated X γ δ e χ M η tol E C ξ dErr)
    (hc : accuracyCost M δ (ratioBound m C) ≤ L) :
    (D i).Perturbed X δ e χ E dErr L tol := by
  obtain ⟨p,hp,_⟩ := hv.exact_root
  intro g hg
  obtain ⟨h₀,h₁,h₂,s,hs,ht⟩ := hv.perturb hg
  refine ⟨hv.amplitude.1,fun t _ => ?_,?_⟩
  · change sgn ((D i).prefactor δ E g * (D i).carry δ t) = _
    exact (sgn_pos_factor ((D i).carry_strict δ t)).trans h₁
  rw [show e^2+e*dErr = e*(e+dErr) by ring]
  exact h.law hv.amplitude.1 hp h₀ hs h₁ ht (le_add_of_nonneg_right hv.error.1) h₂ hv.paid hc

end Trial

variable {h₀ : Vec q → ℝ} {test : Vec q → ℝ → ℝ} {eligible : Vec q → Prop}

include Z in
theorem replacement (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r)
    (h₀c : ContinuousOn h₀ K) (h₀m : ∀ i ∈ K, (D i).b < h₀ i ∧ h₀ i < (D i).v)
    (hm : ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K,
      eligible i → (D i).Match X δ e χ (test i e) C ξ) :
    Replacement K D X δ χ test eligible := by
  obtain ⟨C,hC,ξ,hξ,hmatch⟩ := hm
  obtain ⟨μ,hμ,hv⟩ := compact_positive R.base.compact (R.base.v.sub h₀c)
    (fun _ hi => sub_pos.mpr (h₀m _ hi).2)
  obtain ⟨M,⟨htrial,hg⟩,hM⟩ := (((F.trials Z hr hx hδ hd ha hχ hb hsmall).and
    (Gauge.propagation hδ (hr.stop hx) ha)).and (eventually_ge_atTop (1:ℝ))).exists
  intro G hG err herr hpos
  refine ⟨_,accuracy_pos hM δ (ratioBound m C),fun tol ht => ?_⟩
  obtain ⟨η,hη,h₁,h₂⟩ := (ScaleLimit.pos.and ((ScaleLimit.mul_small 4 (lt_min R.base.pos hξ)).and
    (ScaleLimit.mul_small (M*5) (lt_min hμ ht)))).exists
  obtain ⟨hγ,hm'⟩ := lt_min_iff.mp h₁
  rw [mul_assoc] at h₂
  obtain ⟨hμ',ht'⟩ := lt_min_iff.mp h₂
  have hpay : Tendsto (fun e => ratioBound m C*(e+err e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (ScaleLimit.id_zero.add herr).const_mul (ratioBound m C)
  filter_upwards [hG η hη,hmatch,htrial,hg,R.base.norms hη,ScaleLimit.mul_small M hη,
    ScaleLimit.linear (half_pos hξ) 1,ScaleLimit.mul_small (2*C) (by norm_num : (0:ℝ) < 1/2),
    hpos,herr.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),hpay.eventually_lt_const one_pos]
    with e hk hm₀ he hp hv₀ h₃ h₄ h₅ h₆ h₇ h₈ i hi hel
  have hi' := hi.1
  have hs : μ < (D i).v-h₀ i := hv i hi'
  have hj := (h₀m i hi').1
  rw [one_mul] at h₄
  obtain ⟨hN,hb'⟩ := hk i hi hel
  apply (he i hi').perturbed (M := M) (C := C) (η := η) (ξ := ξ) _ le_rfl
  exact ⟨⟨ha i hi',hv₀ i hi',(hp i hi').toRamp,h₃.le,hγ.le,by linarith only [hμ',hs,hj],ht'⟩,
    hC,h₄,hm₀ i hi' hel,hm'.le,h₅.le,⟨h₆,h₇.le⟩,h₈.le,hN,hb'⟩

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
