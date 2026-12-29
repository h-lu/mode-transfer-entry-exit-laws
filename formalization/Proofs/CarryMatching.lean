module

public import Statement
public import Proofs.CarryEntrance
public import Proofs.ProjectionEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform composition and the first signed matching inequality at finite incident order -/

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

open Arc Prepared
variable {B : ℝ}

include Z in
theorem matching (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (hl : ∀ i ∈ K, (D i).Short X l) (hB : 0 < B) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, ∀ E,
      (D i).IncidentBound δ e l E B → (D i).ArrivalBound X δ e E C ξ := by
  have hx' := hr.stop hx
  obtain ⟨c,hc,ζ,hζ,ht⟩ := F.through Z hr hx hδ hd hl
  obtain ⟨N,_,hg⟩ := linear_stage hδ hx'
  obtain ⟨M,hm,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and hg).exists
  obtain ⟨C,hC,hg'⟩ := ((eventually_gt_atTop (0:ℝ)).and (linear_data hδ hx')).exists
  obtain ⟨ξ,hξ,hb⟩ := (ScaleLimit.pos.and hg').exists
  obtain ⟨L,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (maxCarry M)).and
    ((eventually_ge_atTop (LinearStage.bound M * maxCarry M)).and
      ((eventually_ge_atTop (C * maxCarry M)).and (eventually_ge_atTop (C+M))))).exists
  have hL := (max_pos M).trans_le h₀
  have hw := count_pos m
  let η := ξ/(2*count m)
  have hη : 0 < η := div_pos hξ (mul_pos two_pos hw)
  have hd' : 0 < ξ - count m*η := by
    rw [show count m * η = ξ/2 by unfold η; field_simp]
    linarith
  refine ⟨_,add_pos hc (total_pos hL (mul_pos hB (max_pos M)) m),_,lt_min hζ hd',?_⟩
  filter_upwards [hg,hb,ht,F.subexp hδ hx' hη,R.base.norms hη]
    with e hM hD hT hV hv i hi E hE
  have hh := (hM i hi).prepare (R.base.entry _ hi) (hv i hi) (hD i hi).1
    hC hξ hη (hV i hi).2.2 h₀ h₁ h₂ h₃
  exact hh.finish (hl i hi) hE hB (hM i hi) (hv i hi) (hT i hi) hc hL

include Z in
theorem finite_bound (hr : H.Narrow r) (hi : i ∈ K) (hx : Stop X r)
    (hδ : H.Tiny δ) (hd : Small (F.Inward δ)) (hl : (D i).Short X l) (hβ : 0 < β)
    (ho : (D i).Order X δ j β) :
    ∃ B > 0, Small fun e => (D i).IncidentBound δ e l ((D i).incidentAt X δ j e) B := by
  obtain ⟨U,hU,hb⟩ := F.project_estimate Z hr hi hx hδ hd hl ho.1
  let a := (D i).E X δ j
  let B := max |a| (U / β)
  have ha : β ≤ |a| := ho.2
  have hB : 0 < B := (hβ.trans_le ha).trans_le (le_max_left ..)
  have hu : U ≤ B * β := (div_le_iff₀ hβ).mp (le_max_right ..)
  refine ⟨B,hB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,hb] with e he ht
  constructor
  · rw [incidentAt,abs_mul,abs_of_pos (pow_pos he.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he.1.le he.2.le)).trans (le_max_left ..)
  apply ht.trans
  change U*e^(j+1) ≤ B * (e*|e^j*a|)
  rw [abs_mul,abs_of_pos (pow_pos he.1 _)]
  exact (mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left ha hB.le))
    (pow_pos he.1 (j+1)).le).trans_eq (by ring)

theorem incoming_match (hr : H.Narrow r) (hi : i ∈ K) (hx : Stop X r)
    (hδ : H.Tiny δ) (hd : Small (F.Inward δ))
    (ho : ∃ β > 0, (D i).Order X δ j β) : (D i).IncomingMatch X δ j := by
  obtain ⟨β,hβ,hj⟩ := ho
  obtain ⟨l,hl⟩ := R.base.short hx
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  obtain ⟨B,hB,hb⟩ := F.finite_bound Z hr hi hx hδ hd (hl i hi) hβ hj
  obtain ⟨C,hC,ξ,hξ,hh⟩ := F.matching Z hr hx hδ hd hl hB
  refine ⟨C,hC,ξ,hξ,?_⟩
  filter_upwards [hh,hb] with e he he'
  exact he i hi _ he'

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
