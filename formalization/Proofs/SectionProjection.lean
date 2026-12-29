module

public import Statement
public import Proofs.SectionTail
public import Proofs.ProjectionVector
public import Proofs.AdjointReading
public import Proofs.MiddleThrough
public import Proofs.GapUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform passage from an order-j scalar test to the full entrance vector -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)
include Z

open Agrees Arc
variable {l : ℝ}

theorem uniform_vector (hr : H.Narrow r) (hx : Stop X r)
    (hδ : H.Tiny δ) (hd : Small (F.Inward δ)) (hl : 0 < l)
    (hs : ∀ i ∈ K, (D i).Short X l) (j : ℕ) :
    ∃ B > 0, (∀ i ∈ K, |(D i).E X δ j| ≤ B) ∧ ∃ U > 0, Small fun e =>
      ∀ i ∈ K, (∀ k < j, (D i).E X δ k = 0) →
        let P := D i
        let x := P.a+l
        ‖weighted e P.S (P.incoming δ e).y x -
          P.incidentAt X δ j e • P.regularMap δ x P.a (P.r P.a)‖ ≤ U*e^(j+1) := by
  obtain ⟨_,_,hg⟩ := linear_stage hδ (hr.stop hx)
  obtain ⟨M,hm,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and hg).exists
  obtain ⟨C,hC,hf⟩ := R.quadratic
  have hf' : 0 < max C H.L := lt_max_of_lt_left hC
  obtain ⟨G,hG,hrow⟩ := F.uniform_rows hδ (hr.stop hx) j
  obtain ⟨B,hB,hb,L,hL,htest⟩ := F.common_test hr hδ hx j hl
    (ceiling_pos H hm hf' hδ.1) hG
  let W := Real.exp (G*l) * L + maxCarry M * (2*G*l) * B
  have h₀ := max_pos M
  have hw : 0 < W := by unfold W; positivity
  refine ⟨B,hB,hb,_,allowance_pos hm hG (mul_pos hB h₀).le hw,?_⟩
  filter_upwards [Ioo_mem_nhdsGT H.radius,F.selected_incoming Z hr hx hδ hd,
    hg,hrow,htest,room H hm hl (max C H.L) δ G j,
    ScaleLimit.mul_small (G*l) one_pos,R.base.norms one_pos]
    with e he hin hM hrw ht hq he' hv i hi hz P x
  have h₁ := hs i hi
  have hp := R.base.entry _ hi
  have h₂ := h₁.regular hp
  have h₃ := h₁.start_mem.1
  have hc : ContinuousOn P.lam (P.early l) := (R.base.cont_lam hi).mono fun _ hy => (h₂ hy).1
  have he₀ : e ∈ Ioc 0 H.r := ⟨he.1,he.2.le⟩
  have hM' := hM i hi
  have hf₀ := Z.forced F hi hδ (hr.stop hx) he₀ hf
  have ha := Z.agrees F h₁ he.1 δ
  obtain ⟨hy,hy',hy''⟩ := ha.over_layer hr hi hδ hx h₁ he₀ hf₀ hM' (hv i hi)
  have hu := hrw i hi l h₁
  have hh := hu.reading hl hc ((hp.transport_cont hM'.data.corr).mono h₂) he'.le hy'
    (ht i hi h₁ hz hu hy hy'')
  have hv₁ := (hM'.scalars h₃ h₂).1
  have hprice : RowBounds.price P X δ l j G L ≤ W :=
    add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right hv₁ (by positivity))
      (hb i hi) (abs_nonneg _) (by positivity))
  have hv' := hh.trans (mul_le_mul_of_nonneg_right hprice (pow_pos he.1 _).le)
  have hb₀ : |P.incidentAt X δ j e * P.scalar δ x P.a| ≤ B*maxCarry M*e^j := by
    rw [incidentAt,abs_mul,abs_mul,abs_of_pos (pow_pos he.1 _),abs_of_pos (P.scalar_pos ..)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb i hi) (pow_pos he.1 _).le) hv₁
      (P.scalar_pos ..).le (mul_pos (pow_pos he.1 j) hB).le).trans_eq (by ring)
  have hdone := ha.vector hr hi hδ hx h₁ he₀ hf₀ hM' (hv i hi) hq hG
    (hu.row _ (right_mem_Icc.mpr h₃)) hv' hb₀
  dsimp only [weighted]
  rw [hp.regular_line (h₂ (left_mem_Icc.mpr h₃)),smul_smul,
    (hin i hi).2.2.2.2.2 (Ico_subset_Icc_self h₁.start_mem)]
  exact hdone

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
