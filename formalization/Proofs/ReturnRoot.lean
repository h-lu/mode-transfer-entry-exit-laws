module

public import Statement
public import Proofs.ReturnPhase
public import Proofs.LeadingRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Roots for the transported signed amplitude and the two strict margins -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {A p : ℝ}

def Mark (P : Passage n d m) (δ e z p : ℝ) : Prop :=
  p ∈ Icc P.u P.v ∧ P.pivot δ e p = z

theorem Mark.wave (h : P.Mark δ e z p) : P.wave δ e z p = 1 := by
  simp only [Passage.wave,h.2,sub_self,zero_div,Real.exp_zero]

theorem cost_le_action (h : cost e A ≤ (↑a : WithTop ℝ)) : A ≠ 0 ∧ costReal e A ≤ a := by
  by_cases hz : A = 0
  · simp [cost,hz] at h
  rw [cost,ite_eq_right hz,WithTop.coe_le_coe] at h
  exact ⟨hz,h⟩

theorem cost_gt_action (h : (↑a : WithTop ℝ) < cost e A) (ha : A ≠ 0) : a < costReal e A := by
  rw [cost,ite_eq_right ha,WithTop.coe_lt_coe] at h
  exact h

theorem carry_strict (P : Passage n d m) (δ x : ℝ) : 0 < P.carry δ x := Real.exp_pos _

theorem join_iff_mark (ha : A ≠ 0) : P.Join e (fun t => A * P.carry δ t) p ↔
    P.Mark δ e (costReal e A) p := by
  have hn := (P.carry_strict δ p).ne'
  unfold Join Mark pivot costReal
  rw [abs_mul,abs_of_pos (P.carry_strict δ p),Real.log_mul (abs_ne_zero.mpr ha) hn,
    show Real.log (P.carry δ p) = _ from Real.log_exp _]
  constructor
  · rintro ⟨ht,hh,h⟩
    exact ⟨ht,by linarith⟩
  rintro ⟨ht,h⟩
  exact ⟨ht,mul_ne_zero ha hn,by linarith⟩

namespace Ramp
variable (h : P.Ramp δ e M)
include h

theorem unique_mark (hp : P.Mark δ e z p) (ht : P.Mark δ e z t) : t = p :=
  h.mono.injOn ht.1 hp.1 (ht.2.trans hp.2.symm)

theorem mark (huv : P.u ≤ P.v) (h₀ : P.pivot δ e P.u ≤ z) (h₁ : z ≤ P.pivot δ e P.v) :
    ∃ p, P.Mark δ e z p := by
  obtain ⟨p,hp,hq⟩ := intermediate_value_Icc huv h.cont (show z ∈ Icc _ _ from ⟨h₀,h₁⟩)
  exact ⟨p,hp,hq⟩

theorem mark_from (hs : P.wave δ e z P.u < 1)
    (ht : t ∈ Icc P.u P.v) (hm : M^2*e < P.v-t) (hz : z ≤ P.action e t) :
    ∃ p, P.Mark δ e z p := by
  apply h.mark (ht.1.trans ht.2)
  · rw [wave,Real.exp_lt_one_iff,div_lt_iff₀ h.step,zero_mul] at hs
    exact (sub_neg.mp hs).le
  have hh := h.secant ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [hm,hh,mul_le_mul_of_nonneg_left (abs_le.mp (h.change t ht)).1 h.pos.le,
    mul_le_mul_of_nonneg_left hz h.pos.le]

theorem wave_under (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v)
    (hst : s ≤ t) (hm : M*(M*e+ξ) ≤ t-s) (hz : P.action e t ≤ z) :
    P.wave δ e z s ≤ Real.exp (-ξ/e) := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ h.step.le
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [hm,h.secant hs ht hst,
    mul_le_mul_of_nonneg_left ((abs_le.mp (h.change t ht)).2) h.pos.le,
    mul_le_mul_of_nonneg_left hz h.pos.le]

end Ramp

end Passage
end ReturnLaws
