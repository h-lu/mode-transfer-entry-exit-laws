module

public import Statement
public import Proofs.CornerConstant
public import Proofs.CornerDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform error in the two finite endpoint factors at fixed physical separation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

theorem scaled_ends {S : Scale 0} (hS : 0 < S.α) (hh : 0 < h) (hu : G.Ends a b h u v) :
    S.t G.c u < 0 ∧ 0 < S.t G.c v ∧
      h ≤ |S.t G.c u| * S.α ∧ h ≤ |S.t G.c v| * S.α := by
  have hx := hu.1.2
  have hy := hu.2.1
  have hs : S.t G.c u < 0 := div_neg_of_neg_of_pos (by linarith) hS
  have ht : 0 < S.t G.c v := div_pos (by linarith) hS
  refine ⟨hs,ht,?_,?_⟩
  · rw [abs_of_neg hs,neg_mul,Scale.t,div_mul_cancel₀ _ hS.ne']
    linarith
  rw [abs_of_pos ht,Scale.t,div_mul_cancel₀ _ hS.ne']
  linarith

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem endpoint_error (hh : 0 < h) :
    ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      let s := S.t G.c u
      let t := S.t G.c v
      Leader (F s) (absc (F s)) 0 → Leader (F t) (absc (F t)) 0 →
      |G.rightValue m t - G.leftValue m s - Real.log (G.Cplus m)| ≤ C * S.η := by
  obtain ⟨C,hC,hg⟩ := hc.uniform_small_gap hh
  obtain ⟨D,hD,r,hr,hd⟩ := profile_lip hc.before_positive 1
  obtain ⟨E,hE,p,hp,he⟩ := profile_lip hc.after_positive (-1)
  have ht := (hc.eta_tends.mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at ht
  refine ⟨(E+D)*C,by positivity,?_⟩
  filter_upwards [hg,hc.power_error,ht.eventually (gt_mem_nhds hr),
    ht.eventually (gt_mem_nhds hp)] with e h₁ h₂ h₃ h₄ u v hu S s t hl hv
  obtain ⟨hs,ht',hu',hv'⟩ := scaled_ends (S := S) h₂.1 hh hu
  have hl' := h₁ s hu'
  have hr' := h₁ t hv'
  have hx := (hd _ (hl'.trans_lt h₃)).trans (mul_le_mul_of_nonneg_left hl' hD.le)
  have hy := (he _ (hr'.trans_lt h₄)).trans (mul_le_mul_of_nonneg_left hr' hE.le)
  rw [hc.endpoint_identity hs ht' hl hv,mul_assoc,add_mul]
  exact (abs_sub _ _).trans (add_le_add hy hx)

end Chain

end Graded
end ReturnLaws
