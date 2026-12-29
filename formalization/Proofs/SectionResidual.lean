module

public import Statement
public import Proofs.SectionPoly
public import Proofs.UniformTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform Taylor estimates for the differential residual of a truncated row -/

set_option synthInstance.maxHeartbeats 180000
namespace SectionJet
open Metric
variable {ι κ E F G L : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {K : Set ι} {S : ι → Set E} {f : ι → E → F} {g : ι → E → G}
  {k : ℕ}

open Adjoint
variable {I : ι → Set ℝ} {W : Set ℝ} {n : ℕ}
    {b : ι → ℝ → ℝ → F} {A : ι → ℝ → ℝ → Op n} {T : ι → DualSeries n}

theorem residual_jets (hw : UniqueDiffOn ℝ W)
    (hv : Rect I W (fun (_ : ι) (_ : ℝ) e => e) K)
    (ha : Rect I W A K)
    (hr : ∀ j ≤ k, All K I (fun i => (T i).row j))
    (hs : ∀ j ≤ k, All K I (fun i => (T i).α j)) :
    Rect I W (fun i => residual (A i) (T i) k) K := by
  have h₁ := polynomial (p := fun i => (T i).row) hw hv hr
  have h₂ := polynomial (p := fun i => (T i).α) hw hv hs
  have h₃ := differentiate (p := fun i => (T i).row) hr h₁
  have hm : ContDiff ℝ ∞ (fun z : ℝ × Row n => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  have hc : ContDiff ℝ ∞ (fun z : Row n × Op n => z.1.comp z.2) :=
    contDiff_fst.clm_comp contDiff_snd
  have hp : ContDiff ℝ ∞ (fun z : Row n × Row n => z.1 + z.2) :=
    contDiff_fst.add contDiff_snd
  have hn : ContDiff ℝ ∞ (fun z : Row n × Row n => z.1 - z.2) :=
    contDiff_fst.sub contDiff_snd
  have hh := ((((hv.pair h₃).map hm).pair ((h₁.pair ha).map hc)).map hp)
  exact (hh.pair ((h₂.pair h₁).map hm)).map hn

theorem taylor (h : Rect I W b K) (hw : W ∈ 𝓝 (0:ℝ)) (k : ℕ) :
    ∃ C > 0, Small fun e => ∀ i ∈ K, ∀ x ∈ I i,
      ‖b i x e - trunc k (fun j => coeff j (b i x)) e‖ ≤ C*e^(k+1) := by
  obtain ⟨C,hC,hb⟩ := (vertical_iter h (k+1)).bound
  obtain ⟨r,hr,hw'⟩ := Metric.mem_nhds_iff.mp hw
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with e he i hi x hx
  have hg : Icc 0 e ⊆ W := by
    intro t ht
    apply hw'
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt he.2
  apply trunc_remainder he.1 hC.le
  · intro t ht
    exact (h.smooth i hi (x,t) ⟨hx,hg ht⟩).comp t (f := fun s => (x,s))
      (contDiffAt_const.prodMk contDiffAt_id)
  exact fun t ht => hb i hi (x,t) ⟨hx,hg ht⟩

end SectionJet
end ReturnLaws
