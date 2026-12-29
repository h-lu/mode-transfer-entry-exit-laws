module

public import Statement
public import Proofs.GraphDecay
public import Proofs.ShotRange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Projected errors with a uniform exponentially small factor -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov

def logCost (p : ℕ) (K A : ℝ) := 4*K^2*A + ((p:ℝ)+1)*(2*K^2*A)

structure Estimates (G : Graph s) (S : Shot s) (e d x A ξ : ℝ) : Prop where
  col : ‖G.offset S e d x‖ ≤ A * (S.m e d x * decayFactor ξ e S.left x)
  vari : ‖G.offset₁ S e d x‖ ≤ A * (S.j e d x * decayFactor ξ e S.left x)

namespace Meeting
variable (h : G.Meeting S e d x r K L H J) (ht : G.Estimates S e d x A ξ)
    (ha : 0 ≤ A)
include h ht ha

theorem projected (hb : S.m e d x * decayFactor ξ e S.left x ≤ M) :
    |S.D.P.dual e x (G.err S e d x)| ≤ 2*K^2*A*M*S.m e d x := by
  have hk := h.station.box.pos
  have hm := h.m
  have h₁ := ht.col.trans (mul_le_mul_of_nonneg_left hb ha)
  refine (h.station.box.test _).trans ((mul_le_mul_of_nonneg_left
    (h.err_bound.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hk.le).trans_eq ?_)
  ring

theorem projected₁ (hb : S.m e d x * decayFactor ξ e S.left x ≤ M) :
    |S.D.P.dual e x (G.err₁ S e d x)| ≤ 4*K^2*A*M*S.j e d x := by
  have hk := h.station.box.pos
  have hm := h.m
  have hj := h.j
  have h₁ := ht.col.trans (mul_le_mul_of_nonneg_left hb ha)
  have h₂ := h.err_bound₁.trans (add_le_add
    (mul_le_mul_of_nonneg_left ht.vari (by positivity)) (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  refine (h.station.box.test _).trans ((mul_le_mul_of_nonneg_left h₂ hk.le).trans ?_)
  exact le_trans (le_of_eq (by ring :
    _ = (2*K^2*A*S.j e d x)*(S.m e d x*decayFactor ξ e S.left x) + 2*K^2*A*M*S.j e d x))
    ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl).trans_eq (by ring))

theorem logarithm (hb : S.m e d x * decayFactor ξ e S.left x ≤ M)
    (hM : 0 < S.M e d x) :
    |e * deriv (fun t => Real.log (quotientJ S e d t)) x - G.h S e x (S.m e d x)| ≤
      logCost S.D.p K A * M := by
  rw [h.log_eq hM]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < (S.D.p:ℝ)+1),abs_div,abs_div,
    abs_of_pos h.m,abs_of_pos h.j]
  exact (add_le_add ((div_le_iff₀ h.j).mpr (h.projected₁ ht ha hb))
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ h.m).mpr (h.projected ht ha hb))
      (by positivity))).trans_eq (by unfold logCost; ring)

end Meeting

theorem TrackingInterval.estimates
    (h : G.TrackingInterval S e d S.left b r K L H J)
    (ha : absorbed L 0 ≤ A) (ha' : absorbed L (crossTerm K L J) ≤ A)
    (hx : x ∈ Icc S.left b) :
    G.Estimates S e d x A (Lyapunov.budget L S.D.p) := by
  have hm := (h.meet hx).m
  have hj := (h.meet hx).j
  have hp := decayFactor_pos (Lyapunov.budget L S.D.p) e S.left x
  exact ⟨(h.column hx).trans (mul_le_mul_of_nonneg_right ha (by positivity)),
    (h.variation hx).trans (mul_le_mul_of_nonneg_right ha' (by positivity))⟩


theorem exp_mono (he : 0 < e) (hξ : ξ ≤ η) :
    Real.exp (-η/e) ≤ Real.exp (-ξ/e) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hξ) he.le)

theorem decay_mono (he : 0 < e) (hξ : ξ ≤ η) (hx : a ≤ x) :
    decayFactor η e a x ≤ decayFactor ξ e a x :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hξ) (sub_nonneg.mpr hx)) he.le)

theorem entrance_size (hs : S.Stage) (hω : Allowance ω₀) (hξ : 0 < ξ) :
    ∃ η > 0, Small fun e => ∀ d, Wide ω₀ e d → S.Entrance e d C ξ →
      S.m e d S.left ≤ 2 * Real.exp (-η/e) := by
  obtain ⟨u,hu,hg⟩ := hs.gap (x := S.left) ⟨hs.ordered,hs.left_mem.2⟩
  refine ⟨3*u,by positivity,?_⟩
  filter_upwards [hs.range hω hu,ScaleLimit.pos,ScaleLimit.linear hξ C,
    ScaleLimit.id_zero.eventually (gt_mem_nhds zero_lt_one)] with e hr he hl hb
  intro d hd h
  have hx := hs.subset (show S.left ∈ Icc S.start S.right from ⟨hs.ordered,hs.left_le⟩)
  obtain ⟨hp,hh⟩ := scaledM_bound he (hg _ (right_mem_Icc.mpr hs.ordered)) (hr _ hd _ hx)
  have h₁ := h.2.1
  have h₂ : S.m e d S.left / S.M e d S.left ≤ 2 := by
    linarith only [h₁,hl,hb,le_abs_self (S.m e d S.left / S.M e d S.left - 1),
      abs_nonneg (S.j e d S.left / S.M e d S.left - 1)]
  exact ((div_le_iff₀ hp).mp h₂).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

end Graph
end ReturnLaws

