module

public import Statement
public import Proofs.SectionExtract
public import Proofs.AdjointValue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform tail estimate at the moving section time -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

open Layer RowBounds
variable {l : ℝ}

theorem common_tail (hr : H.Narrow r) (hδ : H.Tiny δ) (hx : Stop X r)
    (j : ℕ) (hl : 0 < l) :
    Small fun e => ∀ i ∈ K, let T := F.expansion δ i
      ContinuousOn ((D i).integrand X δ T (j+2) e) (Ici 0) ∧
      |subtotal (D i) X δ l T j e - (D i).seriesValue X δ T (j+2) e| ≤ e^(j+1) := by
  obtain ⟨s,hs,_,f,hf⟩ := F.integrand_decay hr hδ hx j
  obtain ⟨B,_,hb⟩ := hf.1.uniform 0
  filter_upwards [Ioo_mem_nhdsGT hs,
    ScaleLimit.exponential (mul_pos H.damping hl) (B/H.μ) (↑(j+1:ℕ))] with e he hh i hi T
  have he' := hf.2 i hi e he
  have hv := (hf.1.controlled hi).integrable_on le_rfl he 0
  have hc := hf.1.cont i hi 0 e he
  rw [variation_zero] at hc hv
  refine ⟨hc.congr he'.symm,?_⟩
  have ht := (div_pos hl he.1).le
  have hb' (t) (h : t ∈ Ici (l/e)) :
      ‖(D i).integrand X δ T (j+2) e t‖ ≤ B * Real.exp (-H.μ*t) := by
    rw [← he' (ht.trans h)]
    simpa only [nth_zero,timed] using hb i hi t (ht.trans h) e he
  have hu := Layer.cutoff_error ht H.damping (hv.congr_fun he' measurableSet_Ici) hb'
  rw [← mul_div_assoc,neg_mul,Real.norm_eq_abs] at hu
  rw [Real.rpow_natCast] at hh
  change |(ValidIntegral.initial (D i) δ T (j+2) e + _) -
    (ValidIntegral.initial (D i) δ T (j+2) e + _)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact hu.trans hh.le

theorem common_test (hr : H.Narrow r) (hδ : H.Tiny δ) (hx : Stop X r)
    (j : ℕ) (hl : 0 < l) (hm : 0 < M) (hc : 0 < C) :
    ∃ B > 0, (∀ i ∈ K, |(D i).E X δ j| ≤ B) ∧ ∃ L > 0, Small fun e => ∀ i ∈ K,
      (D i).Short X l → (∀ k < j, (D i).E X δ k = 0) →
      (D i).RowBounds X δ l (F.expansion δ i) j e C →
      (D i).EntryIVP X δ e ((D i).layer X δ e) →
      (∀ t ∈ Icc 0 (l/e),
        ‖Real.exp (-(D i).S ((D i).a+e*t)/e) • ((D i).layer X δ e).2 t‖ ≤ M) →
      |RowBounds.test (D i) X δ (F.expansion δ i) j e (l/e) - (D i).incidentAt X δ j e| ≤ L * e^(j+1) := by
  obtain ⟨B,hB,hb,N,hN,ht⟩ := F.uniform_coeff hr hδ hx j
  have hp := RowBounds.cost_pos hc hl hm
  refine ⟨B,hB,hb,RowBounds.cost C l M + 1 + N,by positivity,?_⟩
  filter_upwards [F.common_tail hr hδ hx j hl,ht] with e he hh i hi hs hz h hy hw
  have ha : ContinuousOn (D i).lam ((D i).early l) := (R.base.cont_lam hi).mono
    fun _ hx => (hs.regular (R.base.entry _ hi) hx).1
  let T := F.expansion δ i
  rw [add_mul,add_mul,one_mul]
  exact (abs_sub_le _ ((D i).seriesValue X δ T (j+2) e) _).trans (add_le_add
    ((abs_sub_le _ (subtotal (D i) X δ l T j e) _).trans
      (add_le_add (h.integrated hs hy ha hm (he i hi).1 hw) (he i hi).2)) (hh i hi hz))

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
