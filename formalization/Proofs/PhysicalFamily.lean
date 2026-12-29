module

public import Statement
public import Proofs.PhysicalBounds
public import Proofs.SectionMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Constants chosen before the scale and the loss level -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}
open Arc Plant

def UniformPhysical (K : Set (Vec q)) (D : Vec q → Passage n d 1)
    (X : ℝ → ℝ) (δ γ χ : ℝ) (j : ℕ) (β : ℝ) :=
  ∃ M ≥ 1, ∃ μ > 0, ∃ B > 0, ∃ N > 0, ∃ C > 0, ∃ ξ > 0, Small fun e =>
    ∀ i ∈ K, (D i).Order X δ j β → (D i).PhysicalData X δ e γ χ j β M μ B N C ξ

namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {H : R.Gauge} {l : ℝ}
variable (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)
include Z

theorem uniform_physical (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r) (ht : 4*δ < r)
    (hc : ContinuousOn (fun i => (D i).b) K) (j : ℕ) (hβ : 0 < β) :
    UniformPhysical K D X δ γ χ j β := by
  have hx' := hr.stop hx
  obtain ⟨B,hB,h₀,C,hC,ξ,hξ,hmatch⟩ := F.uniform_finite_match Z hr hx hδ hd ha hχ j hβ
  obtain ⟨u,hu,hU⟩ := compact_positive R.base.compact (hc.sub R.base.u)
    (fun _ hi => sub_pos.mpr (ha _ hi).ub)
  obtain ⟨v,hv,hV⟩ := compact_positive R.base.compact (R.base.v.sub hc)
    (fun _ hi => sub_pos.mpr (ha _ hi).bv)
  obtain ⟨_,_,hlin⟩ := linear_stage hδ hx'
  obtain ⟨N,hN⟩ := hlin.exists
  obtain ⟨M,hM,htrial,hgeo,hg⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((F.trials Z hr hx hδ hd ha hχ hb ht).and
      ((R.geometry ha).and (Gauge.propagation hδ hx' ha)))).exists
  obtain ⟨μ,hμ,h₁,h₂,h₃⟩ := (ScaleLimit.pos.and
    ((ScaleLimit.mul_small 4 (lt_min R.base.pos hξ)).and
      ((ScaleLimit.mul_small (M*5) (lt_min hv one_pos)).and (Ioo_mem_nhdsGT hu)))).exists
  rw [mul_assoc] at h₂
  obtain ⟨hγ,hξ'⟩ := lt_min_iff.mp h₁
  obtain ⟨hv',hrest⟩ := lt_min_iff.mp h₂
  refine ⟨M,hM,μ,hμ,B,hB,_,pow_pos (max_pos N) 2,C,hC,ξ,hξ,?_⟩
  filter_upwards [htrial,hg,hN,hmatch,R.base.norms hμ,ScaleLimit.mul_small M hμ,
    ScaleLimit.linear (half_pos hξ) 1,ScaleLimit.mul_small (2*C) (by norm_num : (0:ℝ) < 1/2)]
    with e he hg' hL hm hd' hs hl hh i hi ho
  have hw : (D i).Bracket γ δ e M μ 1 := ⟨ha i hi,hd' i hi,(hg' i hi).toRamp,hs.le,
    hγ.le,hv'.le.trans (hV i hi).le,hrest⟩
  have hJ := (hL i hi).along_bounds (R.base.entry i hi)
  rw [one_mul] at hl
  refine ⟨(he i hi).control hi hw (h₃.2.le.trans (hU i hi).le) (hgeo i hi),?_,
    ho,h₀ i hi,hJ.1,hJ.2,hm i hi ho,hξ'.le,hl,hh.le⟩
  intro x hx₀
  exact (F.model_eq hi hδ hx' hx₀ (left_mem_Icc.mpr H.radius.le)).symm.trans
    (F.model_base hi hδ hx₀)

end Plant.Gauge.Walk

end Passage
end ReturnLaws
