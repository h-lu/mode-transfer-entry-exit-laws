module

public import Statement
public import Proofs.ProjectionVector
public import Proofs.AdjointReading
public import Proofs.MiddleThrough

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The whole entrance vector at fixed order on the short section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

open Adjoint Agrees

include Z in
theorem project_estimate (hr : H.Narrow r) (hi : i ∈ K) (hx : Stop X r)
    (hδ : H.Tiny δ) (hd : Small (F.Inward δ)) (hl : (D i).Short X l)
    (hz : ∀ k < j, (D i).E X δ k = 0) :
    let P := D i
    let x := P.a+l
    ∃ U > 0, Small fun e =>
      ‖weighted e P.S (P.incoming δ e).y x -
        P.incidentAt X δ j e • P.regularMap δ x P.a (P.r P.a)‖ ≤ U*e^(j+1) := by
  let P := D i
  let x := P.a+l
  have hp := R.base.entry _ hi
  have hs := hl.regular hp
  have ht := hl.start_mem.1
  have hu := hs (right_mem_Icc.mpr ht)
  have h₀ := hs (left_mem_Icc.mpr ht)
  have hc : ContinuousOn P.lam (P.early l) := (R.base.cont_lam hi).mono
    fun _ hy => (hs hy).1
  obtain ⟨N,_,hg⟩ := linear_stage hδ (hr.stop hx)
  obtain ⟨M,hm,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and hg).exists
  obtain ⟨C,hC,hf⟩ := R.quadratic
  have hf' : 0 < max C H.L := lt_max_of_lt_left hC
  have hj := hr.jet_data hi hδ hx
  obtain ⟨G,hG,hrow⟩ := F.tested hi hδ (hr.stop hx) hl hj.1 j
  obtain ⟨A⟩ := hr.valid_integral hi hδ hx hj.1 (j+2)
  obtain ⟨L,hL,htest⟩ := RowBounds.at_section A hj.1 hj hz hl hc
    (ceiling_pos H hm hf' hδ.1) hG
  have hh := RowBounds.price_pos P X δ hl.pos j hG hL
  let B := |P.E X δ j| * P.scalar δ x P.a
  have hb : 0 ≤ B := mul_nonneg (abs_nonneg _) (P.scalar_pos _ _ _).le
  refine ⟨_,allowance_pos hm hG hb hh,?_⟩
  filter_upwards [Ioo_mem_nhdsGT H.radius,F.selected_incoming Z hr hx hδ hd,
    hg,hrow,htest,room H hm hl.pos (max C H.L) δ G j,
    ScaleLimit.mul_small (G*l) one_pos,R.base.norms one_pos] with e he hin hM hw hv hq he' hr'
  have he₀ : e ∈ Ioc 0 H.r := ⟨he.1,he.2.le⟩
  have hM' := hM i hi
  have hf₀ := Z.forced F hi hδ (hr.stop hx) he₀ hf
  have ha := Z.agrees F hl he.1 δ
  obtain ⟨hy,hy',hb'⟩ := ha.over_layer hr hi hδ hx hl he₀ hf₀ hM' (hr' i hi)
  have hv' := hw.reading hl.pos hc ((hp.transport_cont hM'.data.corr).mono hs) he'.le hy'
    (hv hw hy hb')
  have hb₀ : |P.incidentAt X δ j e * P.scalar δ x P.a| ≤ B*e^j := by
    unfold B incidentAt
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos he.1 _),abs_of_pos (P.scalar_pos ..)]
    exact le_of_eq (by ring)
  have hdone := ha.vector hr hi hδ hx hl he₀ hf₀ hM' (hr' i hi) hq hG
    (hw.row _ (right_mem_Icc.mpr ht)) hv' hb₀
  dsimp only [weighted]
  rw [hp.regular_line h₀,smul_smul,(hin i hi).2.2.2.2.2 (Ico_subset_Icc_self hl.start_mem)]
  exact hdone

include Z in
theorem projected (hr : H.Narrow r) (hi : i ∈ K) (hx : Stop X r)
    (hδ : H.Tiny δ) (hd : Small (F.Inward δ)) (hl : (D i).Short X l) :
    (D i).Projected X δ l := by
  constructor
  · rintro j ⟨β,_,hz,_⟩
    obtain ⟨U,_,hb⟩ := F.project_estimate Z hr hi hx hδ hd hl hz
    refine Asymptotics.IsBigO.of_bound U ?_
    filter_upwards [hb,ScaleLimit.pos] with e he hp
    rw [Real.norm_of_nonneg (pow_pos hp _).le]
    exact he
  intro hz j
  obtain ⟨U,hU,hb⟩ := F.project_estimate Z (j := j) hr hi hx hδ hd hl (fun k _ => hz k)
  refine Asymptotics.IsBigO.of_bound U ?_
  filter_upwards [hb,Ioo_mem_nhdsGT one_pos] with e he hp
  rw [Real.norm_of_nonneg (pow_pos hp.1 _).le]
  rw [incidentAt,hz,mul_zero,zero_smul,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.1.le hp.2.le (Nat.le_succ j)) hU.le)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
