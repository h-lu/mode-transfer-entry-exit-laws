module

public import Statement
public import Proofs.MiddleSelected

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Entrance tracking, clock and interior approximation for the selected physical path -/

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

theorem Recognized.middle {Z : R.Forward id} {B : ℝ} (hz : Recognized Z i δ e)
    (hl : (D i).Short X l)
    (hm : (D i).Middle X δ e ((D i).a+l) (D i).u C M B η
      (Z.slow i δ e) (Z.fast i δ e) (Z.noise X i δ e))
    (ht : t ∈ Icc ((D i).a+l) (D i).u) :
    let P := D i
    let U := P.incoming δ e
    let z := fun x => Real.exp (-P.action e x/e) • U.y x
    ‖z t - P.V X δ e t (P.a+l) (z (P.a+l))‖ + ‖U.w t - P.star X δ e‖ + ‖U.y t‖ ≤
      (3+C*M)*Real.exp (-(2*η)/e) := by
  have hv := Icc_subset_Icc_left hl.start_mem.1 ht
  dsimp only
  rw [hz.2.2.2.2.1 hv,hz.2.2.2.2.2 hv,hz.2.2.2.2.2 (Ico_subset_Icc_self hl.start_mem)]
  exact hm.estimate ht

include Z in
theorem through (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (hs : ∀ i ∈ K, (D i).Short X l) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, (D i).Through X δ e l C ξ := by
  rcases K.eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact ⟨1,one_pos,1,one_pos,Eventually.of_forall (by simp [h])⟩
  have hl := (hs z hz).pos
  obtain ⟨C,hC,M,hM,B,hB,η,hη,hf⟩ := F.middle Z hr hx hδ hl hs
  obtain ⟨L,hL,hg⟩ := F.clock_section hδ (hr.stop hx) hl
  let A := max H.r (max L (3+C*M))
  let ξ := min H.μ (2*η)
  refine ⟨A,lt_max_of_lt_left H.radius,ξ,lt_min H.damping (mul_pos two_pos hη),?_⟩
  filter_upwards [Ioo_mem_nhdsGT H.radius,F.selected_incoming Z hr hx hδ hd,hf,hg]
    with e he hi₀ hb hk i hi
  have h₀ := hs i hi
  have h₁ := (hi₀ i hi).agrees F h₀ he.1
  refine ⟨fun s ht => ?_,?_,fun t ht => ?_⟩
  · have hw := h₁.tracking hi hδ (hr.stop hx) (Ioo_subset_Icc_self he) ht
    rw [mul_comm e H.r] at hw
    exact hw.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) he.1.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht.1))
      (Real.exp_pos _).le (mul_nonneg (lt_max_of_lt_left H.radius).le he.1.le))
  · exact (hk i hi h₀ _ _ h₁).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) he.1.le)
  exact ((hi₀ i hi).middle h₀ (hb i hi) ht).trans (mul_le_mul
    ((le_max_right _ _).trans (le_max_right _ _)) (slack_mono he.1 (min_le_right _ _))
    (Real.exp_pos _).le (lt_max_of_lt_left H.radius).le)

end Walk
end Gauge
end Plant

def Arrival (P : Passage n d m) (X : ℝ → ℝ) (δ e C ξ : ℝ) :=
  let Y := P.incoming δ e
  P.Travels δ e P.u Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a P.u ∧ P.LinearData X δ e C ξ

namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {H : R.Gauge} (F : H.Walk (Stop.reflect X H.r))

theorem arrival (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ) (hd : Small (F.Inward δ)) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, (D i).Arrival X δ e C ξ := by
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  obtain ⟨C,hc,hC⟩ := ((linear_data hδ (hr.stop hx)).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨ξ,hξ,hb⟩ := (ScaleLimit.pos.and hc).exists
  refine ⟨C,hC,ξ,hξ,?_⟩
  filter_upwards [F.selected_incoming Z hr hx hδ hd,hb] with e he ht i hi
  exact ⟨(he i hi).2.1,(he i hi).2.2.1,(he i hi).2.2.2.1,(ht i hi).1⟩

end Plant.Gauge.Walk

end Passage
end ReturnLaws
