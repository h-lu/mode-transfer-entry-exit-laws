module

public import Statement
public import Proofs.ClockSubstitute

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Convergence from the moving left endpoint to any fixed interior cut -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}
variable {Φ : Surface ℝ}

theorem left_integral_limit {f g : ℝ → ℝ} {Y : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ u, ∀ᶠ i in atTop, a i < u) (hg : IntegrableOn g (Iic b))
    (hy : ∀ᶠ i in atTop, ContinuousOn (Y i) (Icc (a i) b) ∧
      ∀ u ∈ Ioc (a i) b, |Y i u| ≤ g u)
    (hl : ∀ u ∈ Iic b, Tendsto (fun i => Y i u) atTop (𝓝 (f u))) :
    Tendsto (fun i => ∫ u in Ioc (a i) b, Y i u) atTop (𝓝 (∫ u in Iic b, f u)) := by
  let D := fun i => (Ioc (a i) b).indicator (Y i)
  let M := (Iic b).indicator (fun u => |g u|)
  have hm : Integrable M := IntegrableOn.integrable_indicator hg.abs measurableSet_Iic
  have hd : ∀ᶠ i in atTop, AEStronglyMeasurable (D i) volume := by
    filter_upwards [hy] with i hi
    exact (((hi.1.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).aestronglyMeasurable
  have hu : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, ‖D i x‖ ≤ M x := by
    filter_upwards [hy] with i hi
    refine Eventually.of_forall fun x => ?_
    unfold D M
    by_cases hx : x ∈ Ioc (a i) b
    · rw [indicator_of_mem hx,Real.norm_eq_abs,indicator_of_mem (show x ∈ Iic b from hx.2)]
      exact (hi.2 _ hx).trans (le_abs_self _)
    rw [indicator_of_notMem hx,norm_zero]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have he : ∀ᵐ x ∂volume, Tendsto (fun i => D i x) atTop (𝓝 ((Iic b).indicator f x)) := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Iic b
    · rw [indicator_of_mem hx]
      refine (hl x hx).congr' ?_
      filter_upwards [ha x] with i hi
      exact (indicator_of_mem (show x ∈ Ioc (a i) b from ⟨hi,hx⟩) _).symm
    rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr (fun i =>
      (indicator_of_notMem (fun h : x ∈ Ioc (a i) b => hx h.2) _).symm)
  have hh := tendsto_integral_filter_of_dominated_convergence M hd hu hm he
  simpa only [D,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Iic] using hh

namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J)
include h

theorem initial_integral (ht : Test S Φ r T K κ) (hb : S.J b < J) :
    Tendsto (fun i => segment G S Φ (ε₀ i) (AtHit S ε₀ τ₀ i) S.left (S.point (ε₀ i) b))
      atTop (𝓝 (κ * ∫ u in Iic b, difference S J u)) := by
  obtain ⟨L,_,hl⟩ := h.dominate ht hb
  rw [← integral_const_mul]
  have hh : Tendsto (fun i => ∫ u in Ioc (S.firstCoord (ε₀ i)) b,
      scaledTest G S Φ (ε₀ i) (AtHit S ε₀ τ₀ i) u) atTop
      (𝓝 (∫ u in Iic b, κ * difference S J u)) := by
    refine left_integral_limit (fun u => h.eps.eventually (h.stage.first_eventually u))
      ((h.stage.inner_partial b).const_mul L) ?_ (fun u hu =>
        h.scaled_limit ht (lt_of_le_of_lt (h.stage.J_mono.monotone hu) hb))
    filter_upwards [hl,h.traverse,h.before hb] with i hi hv hx
    exact ⟨ht.scaled_cont hv hx,fun _ hu => hi _ (S.to_time hv.eps (Ioc_subset_Icc_self hu))⟩
  refine hh.congr' ?_
  filter_upwards [h.positive,h.eps.eventually (h.stage.scaled_inside b)] with i hi he
  exact (substitute h.stage hi he G Φ _).symm

end Rescaled
end Timer
end ReturnLaws
