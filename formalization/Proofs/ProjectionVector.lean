module

public import Statement
public import Proofs.ProjectionCost
public import Proofs.ProjectionTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Damping on a positive subinterval and absorption of the row error -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}

namespace Gauge
open Layer
variable {F : H.Walk (Stop.reflect X H.r)} {f : ℝ → Vec n} {N : ℝ}
namespace Walk.Agrees
variable (ha : F.Agrees i δ e l W Y)

open Arc Projection
variable {j : ℕ} {B A G : ℝ} {V : Row n}

def Room (H : R.Gauge) (M C δ l G e : ℝ) (j : ℕ) :=
  premium H M C * slack (H.μ*(l/2)) e ≤ e^(j+1) ∧
  ceiling H M C δ * slack (Lyapunov.decay (Arc.factor M)*(l/2)) e ≤ e^(j+1) ∧
  fee M G * e ≤ 1/2

theorem room (H : R.Gauge) (hm : 0 < M) (hl : 0 < l) (C δ G : ℝ) (j : ℕ) :
    Small fun e => Room H M C δ l G e j := by
  have ht := half_pos hl
  filter_upwards [ScaleLimit.exponential (mul_pos H.damping ht) (premium H M C) (↑(j+1:ℕ)),
    ScaleLimit.exponential (mul_pos (decay_pos (factor_pos hm)) ht) (ceiling H M C δ) (↑(j+1:ℕ)),
    ScaleLimit.mul_small (fee M G) (by norm_num : (0:ℝ) < 1/2)] with e he hh hs
  rw [Real.rpow_natCast] at he hh
  exact ⟨he.le,hh.le,hs.le⟩

def allowance (M G B L : ℝ) := 2*(fee M G*B+Projection.loss M L)

theorem allowance_pos (hm : 0 < M) (hg : 0 < G) (hb : 0 ≤ B) (hl : 0 < L) :
    0 < allowance M G B L := by
  have := filter_pos hm
  unfold allowance fee Projection.loss
  positivity

include ha in
theorem vector (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) (hp : Room H M C δ l G e j) (hg : 0 < G)
    (hV : ‖V - (D i).l ((D i).a+l)‖ ≤ G*e)
    (ht : |V (weighted e (D i).S Y ((D i).a+l)) - A| ≤ L*e^(j+1))
    (hb : |A| ≤ B*e^j) :
    let P := D i
    ‖weighted e P.S Y (P.a+l) - A • P.r (P.a+l)‖ ≤ allowance M G B L*e^(j+1) := by
  let P := D i
  let s := P.a+l/2
  let b := P.a+l
  let v := weighted e P.S Y s
  have hm := hM.data.pos
  have ho : P.a ≤ s := le_add_of_nonneg_right (half_pos hl.pos).le
  have hs : s < b := add_lt_add_right (half_lt_self hl.pos) _
  have hh := hl.regular (R.base.entry i hi)
  have hu := hM.row b (hh (right_mem_Icc.mpr hl.start_mem.1))
  obtain ⟨J,hJ,hu',hv',_⟩ := hM.piece hs ((Icc_subset_Icc_left ho).trans hh)
  have hd : tail (Arc.factor M) e s b * ‖v‖ ≤ e^(j+1) := by
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right (ha.bounded hr hi hδ hx hl he hf hM hv
      ⟨ho,hs.le⟩) (tail_pos _ _ _ _).le).trans
    rw [Lyapunov.tail,show b-s = l/2 by unfold b s; ring,neg_mul]
    exact hp.2.1
  have hq := hJ.right v
  dsimp only [Arc.Q] at hq
  rw [hu',hv'] at hq
  have hy := hq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (filter_pos hm).le)
  have hz := Projection.full hu.2.2 hu.1 hV
    ((ha.latter hr hi hδ hx hl he hf hM hv).trans hp.1) hm hM.data.small ht hy
  have := filter_pos hm
  exact absorb hu.2.2 hz hb he.1 (by unfold fee; positivity) hp.2.2

end Walk.Agrees
end Gauge
end Plant

end Passage
end ReturnLaws
