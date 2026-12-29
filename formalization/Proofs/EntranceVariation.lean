module

public import Statement
public import Proofs.EntranceAdjusted

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Variation of the nonlinear remainder and displaced linear coefficient on a short section -/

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
variable {B N : ℝ}

theorem correction_change (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ C > 0, ∀ i ∈ K, ∀ e ∈ Ioc 0 (H.r/2), ∀ t ≥ 0,
      ‖F.correction δ i t e - F.correction δ i t 0‖ ≤
        C*e*Real.exp ((((D i).lam (D i).a)-H.gap)*t) := by
  have hj := F.correction_jet hδ (Stop.reflect_jet H.radius hx) 1
  obtain ⟨C,hC,hh⟩ := hj.bound 1 le_rfl H.μ H.damping
  refine ⟨C,hC,fun i hi e he t ht => ?_⟩
  have hs : Icc 0 e ⊆ H.zone.params := (Icc_subset_Icc_right he.2).trans H.right_zone
  have hm (u) (hu : u ∈ Icc 0 e) :
      ‖deriv (F.correction δ i t) u‖ ≤ C * Real.exp (((D i).lam (D i).a-H.gap)*t) := by
    have hd := hh _ hi _ ht _ (hs hu)
    rw [nth,iteratedDeriv_one] at hd
    apply hd.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ ht
    rw [Pi.add_apply,rate]
    linarith only [H.start hi,H.gap_le,H.damping]
  have hd := (convex_Icc 0 e).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hj.smooth i hi t ht u (hs hu)).differentiableAt (by simp)) hm
    (left_mem_Icc.mpr he.1.le) (right_mem_Icc.mpr he.1.le)
  rw [sub_zero,Real.norm_of_nonneg he.1.le,mul_right_comm] at hd
  exact hd

include F in
theorem matrix_change (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Ioc 0 H.r) (ht : x ∈ (D i).early H.r) :
    let P := D i
    ‖P.A X δ e x - P.A₀ P.a‖ ≤ H.L*(e*(1+(x-P.a)/e)) := by
  let P := D i
  let z := (point D i x e (F.terminal i δ e),(0:Vec n))
  let z₀ := (center D i,(0:Vec n))
  have hx' : |x-P.a| ≤ H.r := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_iff_le_add'.mpr ht.2
  have hw := F.displaced hi hδ hx (Ioc_subset_Icc_self he)
  rw [F.selected_star hi hδ hx (Ioc_subset_Icc_self he)] at hw
  have hw' := hw.trans (mul_le_of_le_one_right he.1.le H.small)
  have hh : z ∈ closedBall z₀ H.r := delta_dist D hx' (by rw [abs_of_pos he.1]; exact he.2)
    (hw'.trans he.2) (by simpa using H.radius.le)
  have hl := H.slope i hi z hh z₀ (mem_closedBall_self H.radius.le)
  have hz : R.matrix z = P.A X δ e x :=
    F.model_eq hi hδ hx (H.early_regular hi ht).1 (Ioc_subset_Icc_self he)
  have hz₀ : R.matrix z₀ = P.A₀ P.a := R.matrix_zero hi
  rw [hz,hz₀,← dist_eq_norm z] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ H.Lpos.le
  rw [mul_add,mul_one,mul_div_cancel₀ _ he.1.ne']
  have hv := sub_nonneg.mpr ht.1
  apply delta_dist
  · rw [abs_of_nonneg hv]; exact le_add_of_nonneg_left he.1.le
  · rw [abs_of_pos he.1]; exact le_add_of_nonneg_right hv
  · exact hw'.trans (le_add_of_nonneg_right hv)
  rw [norm_zero]
  exact add_nonneg he.1.le hv

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
