module

public import Statement
public import Proofs.LateLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Sequential limit of the rescaled orbit, retaining the entire terminal rise -/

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

def endpoint (S : Shot s) (τ : ℕ → ℝ) (i : ℕ) := S.D.X (τ i)

def trackAmplitude (S : Shot s) (ε d₀ : ℕ → ℝ) (H : ℝ) (i : ℕ) := lifted H (S.m (ε i) (d₀ i))

structure Run (G : Graph s) (S : Shot s) (r T H : ℝ) (ε d₀ τ : ℕ → ℝ) (t : ℝ) : Prop where
  channel : G.Channel S r T H
  eps : NullSeq ε
  time : t ∈ Icc 0 T
  tendsto : Tendsto τ atTop (𝓝 t)
  trajectory : ∀ᶠ i in atTop, G.Traverse S r T H (ε i) (d₀ i) (τ i)
  terminal : Tendsto (fun i => S.m (ε i) (d₀ i) (S.D.X (τ i))) atTop (𝓝 (G.level S (S.D.X t)))

namespace Run
variable (h : G.Run S r T H ε d₀ τ t)
include h

theorem stage : S.Stage := h.channel.stage
theorem stop : Tendsto (endpoint S τ) atTop (𝓝 (S.D.X t)) :=
  (h.stage.coord.1.at_point (h.channel.strip.time h.time)).continuousAt.tendsto.comp h.tendsto

theorem inside (hx : x ∈ Ico S.left (S.D.X t)) :
    ∀ᶠ i in atTop, x ∈ Icc S.left (S.D.X (τ i)) := by
  filter_upwards [h.stop.eventually (lt_mem_nhds hx.2)] with i hi
  exact ⟨hx.1,hi.le⟩

theorem upto : S.D.X t ∈ Icc S.D.P.b (S.D.X T) := h.channel.coord h.time

theorem lifted_limit (hx : x ∈ Ico S.left (S.D.X t)) :
    Tendsto (fun i => trackAmplitude S ε d₀ H i x) atTop (𝓝 (lifted H (G.branch S) x)) := by
  have hk := div_pos (half_pos h.channel.strip.shape.pos)
    (pow_pos (mult_pos H (S.D.X T)) S.D.p)
  have hi := h.channel.continuous x ⟨hx.1,hx.2.le.trans h.upto.2⟩
  exact rapid_limit h.eps h.stop hk (h.trajectory.mono fun _ hi => hi.rapid) hx (lift_cont H hi)

theorem pointwise (hx : x ∈ Ico S.left (S.D.X t)) :
    Tendsto (fun i => S.m (ε i) (d₀ i) x) atTop (𝓝 (G.branch S x)) := by
  have he := (h.lifted_limit hx).div_const (multiplier H x)
  simpa only [trackAmplitude,lifted,mul_div_cancel_left₀ _ (mult_pos H x).ne'] using! he

theorem parametric :
    ArcLimit (trackAmplitude S ε d₀ H) (endpoint S τ)
      S.left S.D.P.b (S.D.X t) (lifted H (G.level S) (S.D.X t)) (lifted H (G.branch S)) := by
  have hh := h.channel
  refine ⟨hh.left,hh.arc h.time,?_,?_,?_,h.stop,?_,fun _ hx => h.lifted_limit hx⟩
  · intro x hx
    rw [lifted,branch_zero G S hx.2,mul_zero]
  · exact mul_lt_mul_of_pos_left (hh.strip.below _ h.upto) (mult_pos _ _)
  · filter_upwards [h.trajectory] with i hi
    exact ⟨hi.arc,mul_pos (mult_pos _ _) (hi.bounded _ (left_mem_Icc.mpr hi.span.le)).1⟩
  exact ((mult_cont H).continuousAt.tendsto.comp h.stop).mul h.terminal

theorem perturbation (hx : x ∈ Ico S.left (S.D.X t))
    (hc : ContinuousAt (lead (G.f S)) (x,G.branch S x)) :
    Tendsto (fun i => G.drift S (ε i) (d₀ i) x) atTop
      (𝓝 (first (G.f S) x (G.branch S x))) := by
  have hv := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (h.pointwise hx))
  have he := (tendsto_nhds_of_tendsto_nhdsWithin h.eps).const_mul H
  rw [mul_zero] at he
  have hh : Tendsto (fun i => G.drift S (ε i) (d₀ i) x -
      first (G.f S) x (S.m (ε i) (d₀ i) x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [h.trajectory,h.inside hx] with i hi hh
    rw [sub_zero,Real.norm_eq_abs]
    exact hi.linear _ hh
  simpa only [lead,Function.comp_def,sub_add_cancel,zero_add] using! hh.add hv

end Run
end Graph
end ReturnLaws
