module

public import Statement
public import Proofs.TerminalDrift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform parameter bounds for the small terminal problem -/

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

def price (M e : ℝ) := (M*(M+1)+M)*e

structure EndBox (R : Plant K D γ ρ) (i : Vec q) (δ e χ c M : ℝ) : Prop where
  mem : i ∈ K
  frame : (D i).EndFrame γ e M
  field : R.Bounds M
  margin : (M+1)*e < ρ
  weight : ∀ t ∈ Icc (D i).u (D i).v, (D i).weight e χ t ≤ c
  cost : 2*M*M*c ≤ e
  tiny : 2*e ≤ 1
  loss : EndFrame.loss M γ e (price M e) ≤ 1/16
  slow : ‖((D i).incoming δ e).w (D i).u - (D i).w₀‖ ≤ M*e
  initial : M * ‖(D i).profile e χ ((D i).remainderCol ((D i).incoming δ e).y) (D i).u‖ ≤ 1/8

namespace EndBox
variable (h : R.EndBox i δ e χ c M)
include h

theorem side : (D i).Admissible γ := h.frame.side
theorem pos : 0 < M := h.frame.pos
theorem step : 0 < e := h.frame.step.1
theorem tag : 0 < c := (weight_pos ..).trans_le (h.weight _ h.side.u_mem)
theorem priced : 0 ≤ price M e := by
  have := h.step
  have hm := h.pos
  unfold price; positivity
theorem room : e ≤ (M+1)*e := le_mul_of_one_le_left h.step.le
  (le_add_of_nonneg_left h.pos.le)
theorem twice : 2*c ≤ e := by
  have hz : 1 ≤ M*M := one_le_mul_of_one_le_of_one_le h.frame.size h.frame.size
  have hu := mul_le_mul_of_nonneg_right hz h.tag.le
  linarith only [hu,h.cost]
theorem term : M*(2*c)*M ≤ e := (by linarith only [h.cost])
theorem slope : M*c*M ≤ 1/2 := by linarith only [h.cost,h.tiny]

theorem weight_le (hx : x ∈ Icc (D i).u (D i).v)
    (hy : ‖(D i).profile e χ Y x‖ ≤ U) : ‖Y x‖ ≤ c*U := by
  rw [from_profile]
  exact mul_le_mul (h.weight x hx) hy (norm_nonneg _) h.tag.le

theorem width (hb : b ∈ Icc (D i).u (D i).v) : b - (D i).u ≤ M :=
  (sub_le_sub_right hb.2 _).trans h.frame.width

theorem subset (hb : b ∈ Icc (D i).u (D i).v) :
    Icc (D i).u b ⊆ Icc (D i).a (D i).v :=
  Icc_subset_Icc h.side.entry.au.le hb.2

theorem close (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u b W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u b, ‖(D i).profile e χ Y x‖ ≤ 2)
    (ht : t ∈ Icc (D i).u b) : ‖W t-(D i).w₀‖ ≤ (M+1)*e := by
  have hz := hf.moved h.field (h.width hb) (U := 2*c) (fun x hx =>
    (h.weight_le (Icc_subset_Icc_right hb.2 hx) (hy x hx)).trans_eq (mul_comm ..)) ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W (D i).u) _).trans
  rw [hw] at hz ⊢
  exact (add_le_add (hz.trans h.term) h.slow).trans_eq (by ring)

theorem near (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u b W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u b, ‖(D i).profile e χ Y x‖ ≤ 2)
    (ht : t ∈ Icc (D i).u b) : (W t,Y t) ∈ (D i).nearby ρ := by
  have hy' := h.weight_le (Icc_subset_Icc_right hb.2 ht) (hy _ ht)
  rw [mul_comm] at hy'
  exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact (h.close hb hf hw hy ht).trans_lt h.margin),
    mem_ball.mpr (by rw [dist_zero_right]; exact ((hy'.trans h.twice).trans h.room).trans_lt h.margin)⟩

theorem epsilon : e ∈ Icc 0 ρ := ⟨h.step.le,h.room.trans h.margin.le⟩

theorem segment (hf : (D i).Straight e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ (D i).weight e χ x) :
    R.Segment i e (D i).u (D i).v W Y := by
  have hc : c ≤ 2*c := by linarith only [h.tag]
  apply competitor h.field h.mem h.epsilon h.side.uv.le (h.subset h.side.v_mem)
    h.frame.width (c := 2*c) (fun _ hx => ((hy _ hx).trans (h.weight _ hx)).trans hc)
    ((h.twice.trans h.room).trans_lt h.margin) _ hf
  rw [hw]
  exact (add_le_add h.slow h.term).trans_lt (by linarith only [h.margin])

end EndBox

end Plant
end Passage
end ReturnLaws
