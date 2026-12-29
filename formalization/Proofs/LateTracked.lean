module

public import Statement
public import Proofs.LateTerminal
public import Proofs.LateStatic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform control for the exact height selected by the shooting theorem -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem Strip.margin (h : G.Strip S r T) :
    ∃ u > 0, ∀ x ∈ Icc S.D.P.b (S.D.X T),
      u ≤ G.level S x - G.branch S x ∧ u ≤ G.level S x := by
  have hl : ContinuousOn (G.level S) (Icc S.D.P.b (S.D.X T)) :=
    fun _ hx => (h.level _ hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.right.le) (hl.sub h.cont)
  refine ⟨_,sub_pos.mpr (h.below x hx),?_⟩
  intro y hy
  exact ⟨hm hy,(hm hy).trans (sub_le_self _ (h.column _ hy).mem.1)⟩

def trivialAllowance (_ : ℝ) : ℝ := 0

theorem allowed : Allowance trivialAllowance :=
  ⟨Eventually.of_forall fun _ => le_rfl,tendsto_const_nhds⟩

structure Tracked (G : Graph s) (S : Shot s) (r T H : ℝ) : Prop where
  localGraph : G.Local S r
  static : G.Static S r T
  response : ∃ K, G.Response S (G.h S) r T H K
  traces : ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T,
    G.Trace S r H C ξ e (S.target e t)

theorem tracked (hl : G.Local S r) (hs : G.Static S r T)
    (hr : G.Response S (G.h S) r T H K)
    (hC : 0 < C) (hξ : 0 < ξ)
    (hh : Small fun e => ∀ d, Wide trivialAllowance e d → G.Trace S r H C ξ e d) :
    G.Tracked S r T H := by
  obtain ⟨B,_,hb⟩ := hs.shots allowed
  refine ⟨hl,hs,⟨_,hr⟩,C,hC,ξ,hξ,?_⟩
  filter_upwards [hh,hb] with e he hb' t ht
  exact he _ (hb'.2.1.2.2 _ ht).2.1

namespace Tracked
variable (h : G.Tracked S r T H)
include h

theorem channel : G.Channel S r T H := h.response.choose_spec.channel
theorem stage : S.Stage := h.static.stage
theorem strip : G.Strip S r T := h.channel.strip

theorem aligned :
    ∃ K > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T, G.Aligned S e (S.target e t) (S.D.X t) K := by
  obtain ⟨C,hC,ξ,hξ,hh⟩ := h.traces
  obtain ⟨K,hK,ha⟩ := h.localGraph.alignment hC hξ h.channel.left
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,h.static.shooting,ha] with e he hs hv t ht
  have hx := h.strip.coord ht
  exact hv _ _ _ (he _ ht) (hs.hit ht) hx.1 (h.strip.levels _ hx)

theorem allShots : G.AllShots S r T H := by
  obtain ⟨C,_,ξ,_,hh⟩ := h.traces
  obtain ⟨K,hK,ha⟩ := h.aligned
  obtain ⟨u,hu,hm⟩ := h.strip.margin
  refine ⟨h.channel,?_,K,hK,ha.mono (fun _ he t ht => (he t ht).1)⟩
  filter_upwards [hh,h.static.shooting,ha,ScaleLimit.mul_small K hu] with e he hs hv hl t ht
  apply (he _ ht).traverse h.channel ht (hs.hit ht)
  have hx := (hm _ (h.strip.coord ht)).1
  have hy := (abs_le.mp (hv t ht).1).1
  linarith only [hx,hy,hl]

end Tracked
end Graph
end ReturnLaws
