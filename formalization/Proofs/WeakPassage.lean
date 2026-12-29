module

public import Statement
public import Proofs.FlatExclusion
public import Proofs.ReturnReplacement
public import Proofs.CutAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Polynomial-growth clause and product substitution at every first nonzero incident order -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

include Z in
theorem entrance_laws (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (hi : i ∈ K) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => let P := D i
      let Y := P.incoming δ e
      P.Travels δ e P.u Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a P.u ∧
      P.LinearData X δ e C ξ ∧ P.Normalized X δ e ∧ P.ProductData X δ e := by
  obtain ⟨C,hc,hC⟩ := ((Gauge.linear_data hδ (hr.stop hx)).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨ξ,hξ,hb⟩ := (ScaleLimit.pos.and hc).exists
  refine ⟨C,hC,ξ,hξ,?_⟩
  filter_upwards [F.selected_incoming Z hr hx hδ hd,hb,Gauge.products hδ (hr.stop hx)] with e he ht hp
  exact ⟨(he i hi).2.1,(he i hi).2.2.1,(he i hi).2.2.2.1,(ht i hi).1,(ht i hi).2,hp i hi⟩

end Gauge.Walk

namespace Gauge.Walk
variable {l : ℝ} {R : Plant ({0} : Set (Vec 0)) (fun _ => P) γ ρ} {H : R.Gauge}
    (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

include Z in
theorem singleton_weak (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : P.Admissible γ)
    (hχ : Weight ({0} : Set (Vec 0)) (fun _ => P) χ) (hb : R.Region r)
    (hs : 4*δ < r) : P.WeakAt X δ χ := by
  have hi : (0 : Vec 0) ∈ ({0} : Set (Vec 0)) := rfl
  obtain ⟨t,ht,hu⟩ := exists_between ha.bv
  constructor
  · intro j hj
    have hv := F.finite_match Z hr hx hδ hd (fun _ _ => ha) hχ hi hj
    refine ⟨hv,F.replacement Z hr hx hδ hd (fun _ _ => ha) hχ hb hs
      (h₀ := fun _ => t) continuousOn_const (fun _ _ => ⟨ht,hu⟩) ?_⟩
    obtain ⟨C,hC,ξ,hξ,hh⟩ := hv
    exact ⟨C,hC,ξ,hξ,hh.mono fun _ he _ _ _ => he⟩
  intro hv hf
  have hy := F.amplitude_flat Z hr hx hδ hd (fun _ _ => ha) hχ hi hv hf
  exact ⟨hy,F.flat_delay Z hr hx hδ hd (fun _ _ => ha) hχ hb hs hi hy⟩

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
