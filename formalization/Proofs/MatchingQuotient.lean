module

public import Statement
public import Proofs.MatchingResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact quotient for a linear terminal fast field and a nonzero denominator -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}



open Arc

def quotientRow (P : Passage n d m) (X : ℝ → ℝ) (δ e : ℝ) :=
  (P.l P.v).comp (normEvol (P.A X δ e) P.lam e P.v P.u)

theorem LinearStage.denominator (h : P.LinearStage X δ e M N) (ha : P.Admissible γ)
    (he : M*endCost M*e < (maxCarry M)⁻¹) :
    let a := P.quotientRow X δ e (P.r P.u)
    a ≠ 0 ∧ |a - P.carry δ P.v| ≤ M*endCost M*e := by
  obtain ⟨J,hJ,hv,_,hl,_⟩ := h.piece ha.uv ha.entry.finish
  have ht := hJ.leading
  rw [hv,hl,ha.entry.regular_line (ha.entry.finish ha.u_mem)] at ht
  have hh := (P.l P.v).le_of_opNorm_le (h.row _ (ha.entry.finish ha.v_mem)).1
    (plain P X δ e P.v P.u (P.r P.u) - P.scalar δ P.v P.u • P.r P.v)
  rw [map_sub,map_smul,(ha.spectral ha.v_mem).2.1.2.2,smul_eq_mul,mul_one,Real.norm_eq_abs] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left ht h.data.pos.le)
  rw [← mul_assoc] at hb
  intro a
  refine ⟨?_,hb⟩
  have hu := (h.scalars ha.uv.le ha.entry.finish).2
  have hi : (maxCarry M)⁻¹ ≤ P.scalar δ P.v P.u := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
      (inv_pos.mpr (P.scalar_pos ..)) hu
  have hx := (abs_lt.mp (hb.trans_lt (he.trans_le hi))).1
  exact ne_of_gt (by change 0 < P.l P.v (plain P X δ e P.v P.u (P.r P.u)); linarith only [hx])

theorem Mixed.quotient_eq (hm : P.Mixed δ e χ (P.reference δ e χ))
    (ha : P.Admissible γ) (hc : ContinuousOn (P.A X δ e) (Icc P.u P.v))
    (hf : ∀ x ∈ Icc P.u P.v, let Z := P.reference δ e χ
      P.F x (Z.1 x) (Z.2 x) e = P.A X δ e x (Z.2 x))
    (hne : P.quotientRow X δ e (P.r P.u) ≠ 0) :
    P.amp δ e χ = Real.exp (-P.action e P.u/e) *
      P.quotientRow X δ e ((P.incoming δ e).y P.u) / P.quotientRow X δ e (P.r P.u) := by
  let Z := P.reference δ e χ
  have hd : Driven (P.A X δ e) e P.u P.v Z.2 0 := by
    refine ⟨hc,continuousOn_const,fun x hx => ?_⟩
    have hh := (hm.1 x hx).2
    rw [hf x hx] at hh
    simpa only [Pi.zero_apply,add_zero] using hh
  have hy := hd.solution ha.uv.le
  simp only [Pi.zero_apply,map_zero,intervalIntegral.integral_zero,smul_zero,sub_eq_zero] at hy
  have hz : P.quotientRow X δ e (Z.2 P.u) = 0 := by
    change P.l P.v (discount P.lam e P.v P.u • evol (P.A X δ e) e P.v P.u (Z.2 P.u)) = 0
    rw [← hy,map_smul,hm.2.2.2.1,smul_zero]
  have hh := congrArg (P.quotientRow X δ e) hm.vector
  rw [weighted,weighted,map_sub,map_smul,map_smul,map_smul,hz,smul_zero,sub_zero,
    smul_eq_mul,smul_eq_mul] at hh
  exact (eq_div_iff hne).mpr hh.symm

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
theorem quotient (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ)
    (hi : i ∈ K) (hl : 0 < l) (hf : (D i).LinearEnd X δ l) :
    ∃ C > 0, Small fun e => (D i).Quotient X δ e χ C := by
  have hx' := hr.stop hx
  obtain ⟨N,_,hg⟩ := linear_stage hδ hx'
  obtain ⟨ξ,_,hb⟩ := (ScaleLimit.pos.and (F.boxes Z hr hx hδ hd ha hχ)).exists
  obtain ⟨M,hm,hM,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and (hg.and hb)).exists
  have hC := mul_pos hm (cost_positive hm)
  refine ⟨_,hC,?_⟩
  filter_upwards [hM,hc,hf,ScaleLimit.mul_small (M*endCost M) (inv_pos.mpr (max_pos M)),
    ScaleLimit.mul_small (M+1) hl,Ioo_mem_nhdsGT H.radius] with e h₁ h₂ h₃ h₄ h₅ he
  have h := h₂ i hi
  have hv := (h₁ i hi).denominator h.side h₄
  refine ⟨hv.1,hv.2,h.chosen.quotient_eq h.side ?_ ?_ hv.1⟩
  · have hw : (D i).star X δ e ∈ closedBall (D i).w₀ ρ := by
      rw [F.selected_star hi hδ hx' (Ioo_subset_Icc_self he)]
      exact F.terminal_near hi hδ (by rw [abs_of_pos he.1]; exact he.2.le)
    exact (R.lin_cont hi hw ⟨(neg_nonpos.mpr R.radius.le).trans he.1.le,h.epsilon.2⟩).mono
      (h.subset h.side.v_mem)
  intro x ht
  have hy := h.chosen.2.2.2.2
  have hs : slack ξ e ≤ 2*slack ξ e := by linarith only [h.tag]
  have hw := h.physical_close h.side.v_mem h.extends_reference h.chosen.2.1
    (fun _ hu => ((hy _ hu).trans (h.weight _ hu)).trans hs) ht
  have hz := ((hy x ht).trans (h.weight _ ht)).trans ((hs.trans h.twice).trans h.room)
  exact h₃ x ht _ (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.trans h₅.le))
    _ (mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.trans h₅.le))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
