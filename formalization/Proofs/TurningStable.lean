module

public import Statement
public import Proofs.TurningFactor
public import Proofs.WindowLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Persistence of both simple turns, ruling out any additional zeros -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

namespace Profile
variable (h : Profile Q p a b)
include h

theorem positive_near : ∀ᶠ e in 𝓝 p, ∀ t ∈ Icc a b, 0 < h.factor e t :=
  isCompact_Icc.eventually_forall_of_forall_eventually
    fun _ ht => (h.cd ht).continuousAt.eventually (lt_mem_nhds (h.positive ht))

theorem stable : ∀ᶠ e in 𝓝 p, Turns (Q e) a (h.L e) (h.R e) b := by
  have hd := (partial_smooth (h.smooth _ h.mem_l) h.left).continuousAt
  have hu := (partial_smooth (h.smooth _ h.mem_r) h.right).continuousAt
  have hl := hd.eventually_ne h.turns.2.2.2.2.2.1
  have hr := hu.eventually_ne h.turns.2.2.2.2.2.2.1
  filter_upwards [h.ordered,h.zeros,h.equation,h.positive_near,hl,hr] with e ho hz he hp hL hR
  obtain ⟨ha,hg,hb⟩ := ho
  refine ⟨ha,hg,hb,hz.1,hz.2,hL,hR,?_,?_⟩
  · intro x hx
    rw [he]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)) (hp x ⟨(ha.trans hx.1).le,(hx.2.trans hb).le⟩)
  rintro x (hx|hx)
  · rw [he]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx.2.trans hg)))
      (hp _ ⟨hx.1,(hx.2.trans (hg.trans hb)).le⟩)
  rw [he]
  exact mul_pos (mul_pos (sub_pos.mpr (hg.trans hx.1)) (sub_pos.mpr hx.1))
    (hp _ ⟨((ha.trans hg).trans hx.1).le,hx.2⟩)

end Profile

end Turning

namespace Window.Family
open Turning
variable {n : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} (h : W.Family F)
include h

theorem profile : Nonempty (Profile (W.potential F) 0 W.a W.b) :=
  Turning.profile h.turns_zero fun _ ht => (h.potential_smooth ht).self_of_nhds

theorem valid : ∀ᶠ p : Param in 𝓝 0, W.Valid (F p.1) p.2 := by
  obtain ⟨P⟩ := h.profile
  filter_upwards [h.valid_of_turns,P.stable] with p hp ht
  exact hp ⟨_,_,ht⟩

end Window.Family
end ReturnLaws
