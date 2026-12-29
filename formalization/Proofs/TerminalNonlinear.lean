module

public import Statement
public import Proofs.TerminalBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Control of the nonlinearity in the weighted terminal equations -/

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

theorem physical_close (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u b W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u b, ‖Y x‖ ≤ 2*c)
    (ht : t ∈ Icc (D i).u b) : ‖W t-(D i).w₀‖ ≤ (M+1)*e := by
  have hz := hf.moved h.field (h.width hb) hy ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W (D i).u) _).trans
  rw [hw] at hz ⊢
  exact (add_le_add (hz.trans h.term) h.slow).trans_eq (by ring)

theorem band (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u b W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u b, ‖Y x‖ ≤ 2*c)
    (hu : ∀ x ∈ Icc (D i).u b, ‖(D i).profile e χ Y x‖ ≤ U) :
    (D i).BandRun γ e χ b M (price M e) U Y (R.rest i e W Y) := by
  refine ⟨h.frame,⟨h.side,hb,h.step,hf.driven h.mem (h.subset hb)⟩,
    h.priced,hu,fun x hx => ?_⟩
  have hv := h.field.rest_le h.mem (h.subset hb hx) ⟨h.step.le,h.room⟩
    (h.physical_close hb hf hw hy hx) ((hy x hx).trans (h.twice.trans h.room))
  have hh : M*((M+1)*e) ≤ price M e := by
    unfold price
    linarith only [mul_pos h.pos h.step]
  have ht := hu x hx
  rw [profile_norm] at ht ⊢
  apply (mul_le_mul_of_nonneg_left hv (inverse_pos ..).le).trans
  rw [mul_left_comm]
  exact mul_le_mul hh ht (mul_nonneg (inverse_pos ..).le (norm_nonneg _)) h.priced

theorem band_two (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u b W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u b, ‖(D i).profile e χ Y x‖ ≤ 2) :
    (D i).BandRun γ e χ b M (price M e) 2 Y (R.rest i e W Y) :=
  h.band hb hf hw (fun _ hx => (h.weight_le (Icc_subset_Icc_right hb.2 hx)
    (hy _ hx)).trans_eq (mul_comm ..)) hy

theorem apart (hf : R.Segment i e (D i).u (D i).v W Y)
    (hg : R.Segment i e (D i).u (D i).v W' Y') (hw : W (D i).u = W' (D i).u)
    (hz : ∀ x ∈ Icc (D i).u (D i).v, ‖Y' x‖ ≤ (D i).weight e χ x)
    (hu : ∀ x ∈ Icc (D i).u (D i).v, ‖(D i).profile e χ (Y-Y') x‖ ≤ U)
    (ht : t ∈ Icc (D i).u (D i).v) :
    ‖(W-W') t‖ ≤ e*U := by
  have hh := hf.separation (U := c*U) (c := c) h.field hg h.frame.width hw
    (fun _ hx => h.weight_le (Y := Y-Y') hx (hu _ hx)) (fun _ hx => (hz _ hx).trans (h.weight _ hx)) h.slope ht
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h.cost ((norm_nonneg _).trans (hu _ ht)))

theorem band_diff (hf : R.Segment i e (D i).u (D i).v W Y)
    (hg : R.Segment i e (D i).u (D i).v W' Y')
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u) (hw' : W (D i).u = W' (D i).u)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ (D i).weight e χ x)
    (hz : ∀ x ∈ Icc (D i).u (D i).v, ‖Y' x‖ ≤ (D i).weight e χ x)
    (hu : ∀ x ∈ Icc (D i).u (D i).v, ‖(D i).profile e χ (Y-Y') x‖ ≤ U) :
    (D i).BandRun γ e χ (D i).v M (price M e) U (Y-Y')
      (R.rest i e W Y - R.rest i e W' Y') := by
  have hb := h.side.v_mem
  refine ⟨h.frame,⟨h.side,hb,h.step,hf.driven_sub h.mem (h.subset hb) hg⟩,h.priced,hu,?_⟩
  intro x hx
  have hc : c ≤ 2*c := by linarith only [h.tag]
  have hc' := hc.trans (h.twice.trans h.room)
  have hd := h.field.rest_sub (Y := Y) (Y' := Y') h.mem (h.subset hb hx) ⟨h.step.le,h.room⟩
    (h.physical_close hb hf hw (fun _ ht => ((hy _ ht).trans (h.weight _ ht)).trans hc) hx)
    (((hy _ hx).trans (h.weight _ hx)).trans hc')
    (((hz _ hx).trans (h.weight _ hx)).trans hc') W'
  let q := (D i).inverseWeight e χ x
  have hq : 0 < q := inverse_pos ..
  have ht := h.apart hf hg hw' hz hu hx
  have h₀ := ((D i).profile_iff e χ Y' x).mpr (hz _ hx)
  have h₁ := hu x hx
  rw [profile_norm] at h₀ h₁ ⊢
  apply (mul_le_mul_of_nonneg_left hd hq.le).trans
  have hv := mul_le_mul h₀ ht (norm_nonneg _) zero_le_one
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hv h.pos.le,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg h.pos.le ((h.step.le).trans h.room))]


end EndBox

end Plant
end Passage
end ReturnLaws
