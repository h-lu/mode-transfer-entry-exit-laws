module

public import Statement
public import Proofs.MassTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform logarithmic error along every allowed height sequence -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem w_pos (S : Shot s) (he : 0 < e) : 0 < S.w e := Real.rpow_pos_of_pos he _

namespace Stage
variable (h : S.Stage)
include h

theorem G_pos (hc : 0 < S.D.c) (he : 0 < e) (hd : 0 < d) : 0 < S.G e d := by
  have := h.p_cast
  have := h.pos
  have := S.w_pos he
  unfold G
  positivity

theorem root_left {E F : ℕ → ℝ} (hM : Tendsto (fun i => S.G (E i) (F i)) atTop atTop) :
    Tendsto (fun i => S.root (E i) (F i)) atTop atBot ∧
    ∀ᶠ i in atTop, 0 < S.G (E i) (F i) ∧ S.G (E i) (F i)*S.J (S.root (E i) (F i)) = 1 := by
  have hp := hM.eventually (eventually_gt_atTop 0)
  have hz : ∀ᶠ i in atTop, 0 < S.G (E i) (F i) ∧
      S.G (E i) (F i)*S.J (S.root (E i) (F i)) = 1 := by
    filter_upwards [hp,(hM.atTop_mul_const (h.J_pos 0)).eventually (eventually_gt_atTop 1)]
      with i hi hx
    exact ⟨hi,Classical.epsilon_spec (p := fun z => S.G (E i) (F i)*S.J z = 1)
      (h.J_inv ⟨0,hx⟩)⟩
  refine ⟨tendsto_atBot.mpr ?_,hz⟩
  intro z
  filter_upwards [hz,(hM.atTop_mul_const (h.J_pos z)).eventually (eventually_gt_atTop 1)]
    with i hi hx
  exact h.J_mono.le_iff_le.mp (le_of_mul_le_mul_left (hi.2.le.trans hx.le) hi.1)

theorem root_right (hn : Odd S.D.n) {E F : ℕ → ℝ}
    (hp : ∀ᶠ i in atTop, 0 < S.G (E i) (F i))
    (hM : Tendsto (fun i => S.G (E i) (F i)) atTop (𝓝 0)) :
    Tendsto (fun i => S.root (E i) (F i)) atTop atTop := by
  refine tendsto_atTop.mpr fun z => ?_
  have hh := hM.mul_const (S.J z)
  rw [zero_mul] at hh
  filter_upwards [hp,hh.eventually (gt_mem_nhds zero_lt_one)] with i hi hx
  exact h.J_mono.le_iff_le.mp (le_of_mul_le_mul_left
    (hx.le.trans_eq (h.solve hi (.inl hn)).symm) hi)

theorem tails (hc : 0 < S.D.c) (ω₀ : ℝ → ℝ) : S.Tails ω₀ := by
  obtain ⟨C,hC,hl,hr⟩ := h.both_tails
  refine ⟨C,hC,?_⟩
  intro E F he hd
  have hp : ∀ᶠ i in atTop, 0 < S.G (E i) (F i) := by
    filter_upwards [hd,Tendsto.eventually he ScaleLimit.pos] with i hi h₀
    exact h.G_pos hc h₀ hi.1
  constructor
  · intro hm
    obtain ⟨ht,hz⟩ := h.root_left hm
    refine ⟨ht,?_⟩
    filter_upwards [hz,ht.eventually hl] with i hi hv
    exact h.mills hi.1 hi.2 hv
  intro hn hm
  have ht := h.root_right hn hp hm
  refine ⟨ht,?_⟩
  filter_upwards [hp,ht.eventually (hr hn)] with i hi hv
  exact h.mills hi (h.solve hi (.inl hn)) hv

end Stage
end Shot
end ReturnLaws
