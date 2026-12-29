module

public import Statement
public import Proofs.ReturnTrial
public import Proofs.ReturnNearMark

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Family-independent consequences of a physical trial at the terminal section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

open Plant
/-- The three terminal tests used below share the same trajectory estimates.
The root budget is independent of the selected loss sublevel. -/
structure HitControl (P : Passage n d 1) (γ δ e χ M μ : ℝ) : Prop extends
    P.Bracket γ δ e M μ 1 where
  spare : μ ≤ P.b-P.u
  slope : Limited P.lam P.u P.v M
  contact : P.amp δ e χ ≠ 0 → ∀ p, P.Mark δ e (costReal e (P.amp δ e χ)) p →
    ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ e x Y ∧ Outward Y.y x ∧ |x-p| ≤ reach M δ*e
  compare : P.amp δ e χ ≠ 0 → ∀ p, P.Mark δ e (costReal e (P.amp δ e χ)) p →
    ∀ B, B ≠ 0 → ∀ s, P.Mark δ e (costReal e B) s → sgn B = sgn (P.amp δ e χ) →
    ∀ L rt, e ≤ rt → |costReal e B-costReal e (P.amp δ e χ)| ≤ L*(e*rt) → L*rt ≤ 1 →
      P.HitLaw δ e (fun t => B * P.carry δ t) (e*rt) rt (accuracyCost M δ L) (fun _ => True)
  exclude : ∀ t ∈ Icc P.u P.v,
    (P.amp δ e χ ≠ 0 → P.wave δ e (costReal e (P.amp δ e χ)) t ≤ δ/4) → P.Excludes δ e t

namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {Z : R.Forward id}

theorem Trial.control (h : Trial Z X i r M δ e χ) (hi : i ∈ K)
    (hb : (D i).Bracket γ δ e M μ 1) (hs : μ ≤ (D i).b-(D i).u) (hg : Geometry D i M) :
    (D i).HitControl γ δ e χ M μ := by
  refine ⟨hb,hs,hg.slope,?_,?_,fun _ ht => h.toCourse.exclude hi h.room ht⟩
  · intro ha p hp
    obtain ⟨x,hh⟩ := (h.ray ha).find h.room hp
    obtain ⟨T,hT⟩ := h.entry.contact hh
    have hu : R.Aim X i r M δ e χ (costReal e ((D i).amp δ e χ)) (sgn ((D i).amp δ e χ))
        (Z.slow i δ e) (Z.fast i δ e) p x p :=
      ⟨hh,hp.1,by rw [hp.2,sub_self,abs_zero]; exact hb.ramp.step.le⟩
    exact ⟨x,hh.earlier,_,hT,hh.outward h.pressure,hu.location⟩
  intro ha p hp B hB s hs hsg L rt ht hc hl
  exact h.law ha hp hB hs hsg trivial ht hc hl le_rfl

end Plant.Gauge.Walk

end Passage
end ReturnLaws
