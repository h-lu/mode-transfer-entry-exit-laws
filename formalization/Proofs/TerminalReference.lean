module

public import Statement
public import Proofs.TerminalParameters

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Existence, uniqueness and physical bounds for the chosen mixed trajectory -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}
open EndFrame
namespace EndBox
variable (h : R.EndBox i δ e χ c M)
include h

theorem chosen : (D i).Mixed δ e χ ((D i).reference δ e χ) :=
  Classical.epsilon_spec h.solve

theorem extends_reference :
    R.Segment i e (D i).u (D i).v ((D i).reference δ e χ).1 ((D i).reference δ e χ).2 :=
  h.segment h.chosen.1 h.chosen.2.1 h.chosen.2.2.2.2

theorem mixed_bound (ht : t ∈ Icc (D i).u (D i).v) :
    ‖((D i).reference δ e χ).1 t - ((D i).incoming δ e).w (D i).u‖ ≤ M*M*c := by
  rw [← h.chosen.2.1]
  exact (h.extends_reference.moved h.field h.frame.width
    (fun _ hx => (h.chosen.2.2.2.2 _ hx).trans (h.weight _ hx)) ht).trans_eq (by ring)

theorem mixed_data (hc : c = slack ξ e)
    (hs : ‖((D i).incoming δ e).w (D i).u - (D i).star X δ e‖ ≤ C*c)
    (h₁ : 2*M ≤ N) (h₂ : M*M+C ≤ N) :
    (D i).MixedData X δ e χ N ξ := by
  refine ⟨h.chosen,fun _ hz => h.unique hz h.chosen,
    (h.left h.chosen).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)),fun x hx => ?_⟩
  refine ⟨(h.weight _ hx).trans_eq hc,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (((D i).incoming δ e).w (D i).u) _).trans
  apply (add_le_add (h.mixed_bound hx) hs).trans
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right h₂ h.tag.le).trans_eq (congrArg (N*·) hc)

end EndBox
end Plant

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
theorem mixed_data (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ) (hd : Small (F.Inward δ))
    (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, (D i).MixedData X δ e χ C ξ := by
  obtain ⟨C,hC,ζ,hζ,hs⟩ := F.u_slow Z hr hx hδ hd
  obtain ⟨ξ,hξ,hb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hζ)).and
    (F.boxes Z hr hx hδ hd ha hχ)).exists
  obtain ⟨M,hm,hM⟩ := (hb.and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨max (2*M) (M*M+C),lt_max_of_lt_left (mul_pos two_pos hM),ξ,hξ.1,?_⟩
  filter_upwards [hs,hm] with e hu hv i hi
  apply (hv i hi).mixed_data (C := C) rfl _ (le_max_left ..) (le_max_right ..)
  exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hu i hi)).trans
    (mul_le_mul_of_nonneg_left (slack_mono (hv i hi).step hξ.2.le) hC.le)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
