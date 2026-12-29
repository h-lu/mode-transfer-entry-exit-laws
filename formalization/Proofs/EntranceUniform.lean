module

public import Statement
public import Proofs.EntranceTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform signed projection for all incident amplitudes above a fixed margin -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
variable {χ ζ c N U : ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

open Arc
include Z

theorem uniform_projection (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) :
    ∃ l > 0, (∀ i ∈ K, (D i).Short X l) ∧
      ∃ C > 0, Small fun e => ∀ i ∈ K, let P := D i
        let x := P.a+l
        |P.incident δ| ≤ C ∧ ‖weighted e P.S (P.incoming δ e).y x -
          P.incident δ • P.regularMap δ x P.a (P.r P.a)‖ ≤ C*e := by
  let η := H.gap/4
  have hη : 0 < η := div_pos H.gap_pos (by norm_num)
  have hx₀ := hr.stop hx
  obtain ⟨l,hl,hs⟩ := R.base.margin_section hx₀ hη
  obtain ⟨C,hC,B,hB,hb⟩ := F.source_small hδ hx₀ hη (by unfold η; linarith) hs
  obtain ⟨N,_,hg⟩ := linear_stage hδ hx₀
  obtain ⟨M,hm⟩ := hg.exists
  let U := 1+LinearStage.bound M*C/η+B*endCost M
  refine ⟨l,hl,fun _ hi => (hs _ hi).1,max B U,lt_max_of_lt_left hB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos H.radius),hm,R.base.norms one_pos,
    F.selected_incoming Z hr hx hδ hd,ScaleLimit.linear (by positivity : 0 < 3*η*l) B]
      with e he hM hv h₀ ht i hi
  have he' : e ∈ Ioc 0 (H.r/2) := ⟨he.1,he.2.le⟩
  have hh := hb _ hi _ he'
  have hk := (hs _ hi).1
  have ha := (h₀ i hi).agrees F hk he.1
  have hp := F.projection_zero hi hδ hx₀ he' hk (hM _ hi) (hv _ hi)
    hC hη ha hh.1 hh.2.1 (hh.2.2.trans ht)
  exact ⟨hh.1.trans (le_max_left ..),hp.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) he.1.le)⟩

theorem uniform_arrival (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (hβ : 0 < β) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, let P := D i
      β ≤ |P.incident δ| → P.ArrivalBound X δ e (P.incident δ) C ξ := by
  obtain ⟨l,_,hl,C,hC,hb⟩ := F.uniform_projection Z hr hx hδ hd
  let B := max C (C/β)
  have hB : 0 < B := lt_max_of_lt_left hC
  obtain ⟨U,hU,η,hη,h⟩ := F.matching Z hr hx hδ hd hl hB
  refine ⟨U,hU,η,hη,?_⟩
  filter_upwards [h,hb,ScaleLimit.pos] with e he hh hp i hi P hk
  apply he i hi (P.incident δ)
  have hv := hh i hi
  refine ⟨hv.1.trans (le_max_left ..),hv.2.trans ?_⟩
  have ht : C ≤ B*β := (div_le_iff₀ hβ).mp (le_max_right ..)
  exact (mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left hk hB.le)) hp.le).trans_eq (by ring)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
