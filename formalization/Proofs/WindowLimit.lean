module

public import Statement
public import Proofs.WindowSmooth
public import Proofs.WindowReduction
public import Proofs.DuoTurns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The limiting turns and uniform nonsingularity of the scalar charts -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

namespace Family
variable (h : W.Family F)
include h

theorem turns_zero : Turns (W.potential F 0) W.a W.l W.r W.b := by
  apply Duo.turn_transfer (Q := fun t => W.disc (F 0) t / 4) _ (fun _ ht => h.Q_limit ht)
  obtain ⟨ha,hlr,hb,hl,hr,hL,hR,hn,hp⟩ := h.hyp.1
  refine ⟨ha,hlr,hb,by simp only [hl,zero_div],by simp only [hr,zero_div],?_,?_,?_,?_⟩
  · rw [deriv_div_const]; exact div_ne_zero hL (by norm_num)
  · rw [deriv_div_const]; exact div_ne_zero hR (by norm_num)
  · exact fun t ht => div_neg_of_neg_of_pos (hn t ht) (by norm_num)
  exact fun t ht => div_pos (hp t ht) (by norm_num)

theorem valid_of_turns :
    ∀ᶠ p : Param in 𝓝 0, (∃ l r, Turns (W.potential F p) W.a l r W.b) →
      W.Valid (F p.1) p.2 := by
  have hu : ∀ᶠ p : Param in 𝓝 0, ∀ x ∈ Icc W.a W.b, W.Coefficients F (p,x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => h.coefficients ht
  filter_upwards [h.reduction 3,hu] with p hr hc ht
  refine ⟨hr.1,fun t hx => ?_,ht⟩
  have hv := hr.2 t hx
  exact ⟨chosen hv.split,hv.split,hv.rows,(hc t hx).valid⟩

theorem limit_chart (ht : t ∈ Icc W.a W.b) :
    W.chart (F 0) 0 t = 1 := (h.limit ht).chart_zero
end Family

end Window
end ReturnLaws
