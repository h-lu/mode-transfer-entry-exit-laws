module

public import Statement
public import Proofs.LateExact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Joint limits of the state, normalized variation and radial velocities at the hit -/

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

theorem close_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℕ → E} {z : E} (hf : Tendsto f atTop (𝓝 z)) (he : NullSeq ε)
    (hh : ∀ᶠ i in atTop, ‖g i - f i‖ ≤ C*ε i) :
    Tendsto g atTop (𝓝 z) := by
  have h₀ := (tendsto_nhds_of_tendsto_nhdsWithin he).const_mul C
  rw [mul_zero] at h₀
  have hv := squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hh h₀
  simpa using! (tendsto_zero_iff_norm_tendsto_zero.mpr hv).add hf

theorem field_cont_of_route (h : S.Route R Q) (hx : x ∈ Icc S.start S.right)
    (hy : ‖y‖ ≤ S.δ) :
    ContinuousAt (fun z : ℝ × Vec s × ℝ => S.D.field z.1 z.2.1 z.2.2) (x,y,0) := by
  have ha := (h.stage.regular.matrix.at_point (x := (0,x))
    ⟨rfl,h.stage.subset hx⟩).continuousAt
  have hn := (h.bounds.smooth.at_point (x := (x,y,0))
    ⟨hx,by simpa using hy.trans h.ball,le_rfl,h.bounds.pos.le⟩).continuousAt
  exact ((ha.comp (f := fun z : ℝ × Vec s × ℝ => (z.2.2,z.1))
    (continuousAt_snd.snd.prodMk continuousAt_fst)).clm_apply continuousAt_snd.fst).add hn

def finalState (G : Graph s) (S : Shot s) (t : ℝ) :=
  G.Y 0 (S.D.X t) (G.level S (S.D.X t))

def finalTangent (G : Graph s) (S : Shot s) (t : ℝ) :=
  deriv (G.Y 0 (S.D.X t)) (G.level S (S.D.X t))

def finalSlope (G : Graph s) (S : Shot s) (t : ℝ) :=
  Shot.radial (G.finalState S t) (G.finalTangent S t)

theorem Strip.final_size (h : G.Strip S r T) (ht : t ∈ Icc 0 T) :
    ‖G.finalState S t‖ = S.δ := (h.levels _ (h.coord ht)).norm

theorem Strip.final_slope_pos (h : G.Strip S r T) (ht : t ∈ Icc 0 T) :
    0 < G.finalSlope S t := by
  have hh := h.levels _ (h.coord ht)
  have hd := (vertical_deriv ((hh.smooth _ hh.mem).differentiableAt (by simp))).differentiableAt
  have hp := norm_derivative hd.hasDerivAt (h.stage.pos.trans_eq (h.final_size ht).symm)
  exact hh.slope.trans_eq hp.deriv

structure HitSeq (G : Graph s) (S : Shot s) (r T H : ℝ) (ε τ : ℕ → ℝ) (t : ℝ) : Prop where
  tracked : G.Tracked S r T H
  eps : NullSeq ε
  range : ∀ᶠ i in atTop, τ i ∈ Icc 0 T
  time : t ∈ Icc 0 T
  tendsto : Tendsto τ atTop (𝓝 t)

namespace HitSeq
variable (h : G.HitSeq S r T H ε τ t)
include h

theorem run : G.Run S r T H ε (AtHit S ε τ) τ t :=
  h.tracked.allShots.run h.eps h.range h.time h.tendsto

theorem level : Tendsto (fun i => G.level S (S.D.X (τ i))) atTop (𝓝 (G.level S (S.D.X t))) :=
  (h.tracked.strip.level_cont _ h.time).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto,h.range⟩)

theorem state : Tendsto (fun i => S.y (ε i) (AtHit S ε τ i) (S.D.X (τ i))) atTop
    (𝓝 (G.finalState S t)) := by
  obtain ⟨K,_,hh⟩ := h.tracked.aligned
  have hv := h.tracked.strip.levels _ h.run.upto
  have ha := (hv.smooth _ hv.mem).continuousAt.tendsto.comp (h.run.stop.prodMk_nhds h.level)
  apply close_limit (C := K) ha h.eps
  filter_upwards [h.eps.eventually hh,h.range] with i hi hx
  exact (hi _ hx).2.1

theorem tangent : Tendsto (fun i => normalized S (ε i) (AtHit S ε τ i) (S.D.X (τ i))) atTop
    (𝓝 (G.finalTangent S t)) := by
  obtain ⟨K,_,hh⟩ := h.tracked.aligned
  have hv := h.tracked.strip.levels _ h.run.upto
  have ha := (jac_tangent (hv.smooth _ hv.mem)).continuousAt.tendsto.comp
    (h.run.stop.prodMk_nhds h.run.terminal)
  apply close_limit (C := K) ha h.eps
  filter_upwards [h.eps.eventually hh,h.range] with i hi hx
  exact (hi _ hx).2.2


theorem slope : Tendsto (fun i => normalSlope S (ε i) (AtHit S ε τ i) (S.D.X (τ i))) atTop
    (𝓝 (G.finalSlope S t)) :=
  (h.state.inner (𝕜 := ℝ) h.tangent).div h.state.norm
    (h.tracked.stage.pos.trans_eq (h.tracked.strip.final_size h.time).symm).ne'

theorem velocity (hr : S.Route R Q) :
    Tendsto (fun i => S.speedAt (ε i) (AtHit S ε τ i) (S.D.X (τ i))) atTop
      (𝓝 (G.f S 0 (S.D.X t) (G.level S (S.D.X t)) * G.finalSlope S t)) := by
  have hs := h.tracked.stage
  have hx := hs.full (h.tracked.strip.time h.time)
  have hy := h.tracked.strip.final_size h.time
  have hv := (field_cont_of_route hr hx hy.le).tendsto.comp
    (h.run.stop.prodMk_nhds (h.state.prodMk_nhds (tendsto_nhds_of_tendsto_nhdsWithin h.eps)))
  have hh := h.tracked.strip.levels _ h.run.upto
  obtain ⟨ρ,hρ,B,_,hg⟩ := h.tracked.localGraph.2.1
  have hi := (hg.2.2.2.2.2 _ (hs.span (h.tracked.strip.time h.time)) _
    (member ⟨hh.pos,hh.lt⟩)).2 0 (left_mem_Icc.mpr hρ.le)
  have he : S.D.field (S.D.X t) (G.finalState S t) 0 =
      G.f S 0 (S.D.X t) (G.level S (S.D.X t)) • G.finalTangent S t := by
    simpa only [finalState,finalTangent,zero_smul,zero_add] using hi.2.2.symm
  have hl := (h.state.inner (𝕜 := ℝ) hv).div h.state.norm (hs.pos.trans_eq hy.symm).ne'
  rw [finalSlope,← radial_smul,← he]
  exact hl

end HitSeq
end Graph
end ReturnLaws
