module

public import Statement
public import Proofs.MassOutside
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Bounds through the earlier of first contact and the final section -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

structure Band (S : Shot s) (T e d C ξ K L B : ℝ) : Prop extends S.Comparison T e d C ξ K where
  cut : S.Cut B
  positive : 0 < L
  rate : S.RateBound L
  initial : |S.stock e d (-S.T₁)-1| ≤ e
  short : B*S.length e d < T

def capacity (S : Shot s) (K : ℝ) := S.edge + 4*K
def cost (S : Shot s) (K L B : ℝ) := L*S.logWeight B*S.capacity K
def innerCost (S : Shot s) (K L B : ℝ) := K*S.cost K L B / (S.D.p*S.D.c)
def outerCost (S : Shot s) (K : ℝ) := K*S.factor / (S.D.p*S.D.c)
def front (S : Shot s) (C K : ℝ) := 1+(S.overhead C K+1)*S.edge

namespace Band
variable (h : S.Band T e d C ξ K L B)
include h

theorem stage : S.Stage := h.sample.stage
theorem feedback : 0 < S.D.c := h.sample.feedback
theorem span : T < S.T₁ := by linarith only [h.sample.window,h.stage.length]
theorem within : B*S.length e d < S.T₁ := h.short.trans h.span
theorem width : 0 < B*S.length e d := mul_pos h.cut.pos h.scale.pos

theorem mem (ht : |t| ≤ B*S.length e d) : t ∈ Icc (-S.T₁) S.T₁ :=
  abs_le.mp (ht.trans h.within.le)

theorem cap_pos : 0 < S.capacity K :=
  add_pos (h.stage.edge_pos h.feedback) (mul_pos (by norm_num) h.toComparison.K_pos)

theorem cost_pos : 0 < S.cost K L B :=
  mul_pos (mul_pos h.positive (S.logWeight_pos B)) h.cap_pos

theorem inner_pos : 0 < S.innerCost K L B :=
  div_pos (mul_pos h.toComparison.K_pos h.cost_pos) (mul_pos h.stage.p_cast h.feedback)

theorem outer_pos : 0 < S.outerCost K :=
  div_pos (mul_pos h.toComparison.K_pos (h.stage.factor_pos h.feedback))
    (mul_pos h.stage.p_cast h.feedback)

theorem front_pos : 0 < S.front C K :=
  add_pos one_pos (mul_pos (add_pos h.toComparison.overhead_pos one_pos)
    (h.stage.edge_pos h.feedback))

theorem stock_anti (hu : S.StopAt e d u) : AntitoneOn (S.stock e d) (Icc (-S.T₁) u) := by
  apply anti_of_slope
  intro t ht
  have ht' := h.toComparison.balance hu ht
  exact ⟨_,ht'.stock.hasDerivWithinAt,(neg_neg_of_pos ht'.positive).le⟩

theorem stock_range (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u) :
    S.stock e d t ∈ Ioc 0 2 := by
  refine ⟨(h.toComparison.balance hu ht).data.gradient.pos,
    (h.stock_anti hu (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans ?_⟩
  linarith only [h.scale.unit,(abs_le.mp h.initial).2]

theorem decrease (hu : S.StopAt e d u) (hx : x ∈ Icc (-S.T₁) u)
    (hy : y ∈ Icc (-S.T₁) u) (hxy : x ≤ y) :
    S.stock e d x - S.stock e d y ≤ S.overhead C K*(S.mass e d y-S.mass e d x) := by
  have hm : MonotoneOn (fun t => S.stock e d t + S.overhead C K*S.mass e d t) (Icc (-S.T₁) u) := by
    apply mono_of_slope
    intro t ht
    have hv := h.toComparison.balance hu ht
    exact ⟨_,(hv.stock.add (hv.mass.const_mul _)).hasDerivWithinAt,
      by linarith only [hv.upper]⟩
  have hd := hm hx hy hxy
  dsimp only at hd
  linarith only [hd]

theorem mass_bound (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u) :
    S.mass e d t ≤ S.capacity K := by
  have hm : AntitoneOn (fun t => S.mass e d t + 2*K*S.stock e d t) (Icc (-S.T₁) u) := by
    apply anti_of_slope
    intro t ht
    have hv := h.toComparison.balance hu ht
    exact ⟨_,(hv.mass.add (hv.stock.const_mul _)).hasDerivWithinAt,by linarith only [hv.lower]⟩
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  have ha := hm h₀ ht ht.1
  dsimp only at ha
  have hb := (h.sample.mono.monotone (neg_le_neg h.within.le)).trans
    (h.scale.mass_edge h.sample.height h.feedback h.cut)
  have hh := (h.stock_range hu h₀).2
  have hi := (h.stock_range hu ht).1
  have hk := h.toComparison.K_pos
  unfold capacity
  nlinarith only [ha,hb,mul_le_of_le_one_right (h.stage.edge_pos h.feedback).le h.scale.unit,
    mul_le_mul_of_nonneg_left hh hk.le,mul_pos hk hi]

theorem rate_inner (hu : S.StopAt e d u) (ht : t ≤ u) (hw : |t| ≤ B*S.length e d) :
    e*S.rate e d t ≤ S.cost K L B * S.length e d^(S.D.n-1) := by
  apply (h.scale.rate_le h.sample.parameter h.rate h.positive hw).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.mass_bound hu ⟨(h.mem hw).1,ht⟩) (mul_pos h.positive (S.logWeight_pos _)).le)
    (pow_pos h.scale.pos _).le

theorem size_bound (ht : t ∈ Icc (-S.T₁) S.T₁) (hr : e*S.rate e d t ≤ R) :
    S.M e d (S.D.X t)^S.D.p ≤ K*R/(S.D.p*S.D.c) := by
  have hp := mul_pos h.stage.p_cast h.feedback
  have he := h.sample.eps
  have hh := h.sample.rate_pos t
  rw [h.sample.size_eq ht]
  apply (le_div_iff₀ hp).mpr
  calc
    _ = S.D.P.R S.D.n e t^S.D.p*(e*S.rate e d t) := by field_simp [h.stage.p_cast.ne',h.feedback.ne']
    _ ≤ _ := mul_le_mul (h.chart.radius _ ht) hr (by positivity) h.toComparison.K_pos.le

theorem size_inner (hu : S.StopAt e d u) (ht : t ≤ u) (hw : |t| ≤ B*S.length e d) :
    S.M e d (S.D.X t)^S.D.p ≤ S.innerCost K L B * S.length e d^(S.D.n-1) := by
  exact (h.size_bound (h.mem hw) (h.rate_inner hu ht hw)).trans_eq (by unfold innerCost; ring)

theorem size_outer (ht : t ∈ Icc (-S.T₁) S.T₁)
    (hw : t ≤ -(B*S.length e d) ∨ Even S.D.n ∧ B*S.length e d ≤ t) :
    S.M e d (S.D.X t)^S.D.p ≤ S.outerCost K * e := by
  have hr := h.scale.rate_small h.sample.height h.feedback h.cut hw
  have hr' := (mul_le_of_le_one_left (h.sample.rate_pos t).le h.scale.unit).trans hr
  exact (h.size_bound ht hr').trans_eq (by unfold outerCost; ring)

theorem initial_error (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u)
    (hw : t ≤ -(B*S.length e d)) :
    |S.stock e d t + S.mass e d t - 1| ≤ S.front C K*e := by
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hm := (h.sample.mono.monotone hw).trans
    (h.scale.mass_edge h.sample.height h.feedback h.cut)
  have hi := abs_le.mp h.initial
  have hb := h.stock_anti hu h₀ ht ht.1
  have hd := h.decrease hu h₀ ht ht.1
  have hn := h.sample.mass_pos t
  have hp := h.toComparison.overhead_pos
  have he := h.sample.eps
  have ha := h.stage.edge_pos h.feedback
  unfold front
  apply abs_le.mpr
  constructor <;> linarith only [hm,hi.1,hi.2,hb,hd,hn,mul_pos hp (h.sample.mass_pos (-S.T₁)),
    mul_le_mul_of_nonneg_left hm hp.le,mul_pos hp (mul_pos ha he)]

end Band
end Shot
end ReturnLaws
