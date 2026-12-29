module

public import Statement
public import Proofs.SectionRight
public import Proofs.SectionValue
public import Proofs.EntryCompare

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform extraction of the incident coefficient and its first omitted order -/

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

theorem uniform_coeff (hr : H.Narrow r) (hδ : H.Tiny δ) (hx : Stop X r) (j : ℕ) :
    ∃ B > 0, (∀ i ∈ K, |(D i).E X δ j| ≤ B) ∧ ∃ C > 0, Small fun e =>
      ∀ i ∈ K, (∀ k < j, (D i).E X δ k = 0) →
        |(D i).seriesValue X δ (F.expansion δ i) (j+2) e - (D i).incidentAt X δ j e| ≤ C*e^(j+1) := by
  obtain ⟨s,hs,ht,f,hf⟩ := F.integrand_decay hr hδ hx j
  have hv := F.value_jets hδ (hr.stop hx) ht hf
  obtain ⟨B,hB,hb⟩ := (hv.iter j).bound
  obtain ⟨C,hC,hc⟩ := (hv.iter (j+1)).bound
  let D₀ := ‖(j.factorial:ℝ)⁻¹‖ * B
  have he (i) (hi : i ∈ K) :
      |(D i).E X δ j| ≤ D₀ ∧ ∀ e ∈ Ioo 0 s,
        |(D i).seriesValue X δ (F.expansion δ i) (j+2) e -
          trunc j (fun k => (D i).E X δ k) e| ≤ C*e^(j+1) := by
    have hd := F.dualExpansion hi hδ (hr.stop hx)
    obtain ⟨A⟩ := hr.valid_integral hi hδ hx hd (j+2)
    have ha : A.value =ᶠ[𝓝[≥] 0] (D i).seriesValue X δ (F.expansion δ i) (j+2) :=
      (eventually_mem_set.mpr (Icc_mem_nhdsGE A.radius)).mono fun _ he => A.value_eq he
    have hh := SectionJet.estimates hs hC
      (A.value_cd.contDiffAt (A.control.opened.mem_nhds A.origin)) ha
      (F.value_eq hf hi) (hv.smooth i hi) (hb i hi) (hc i hi)
    have hp (k) (hk : k ≤ j) :
        coeff k ((D i).seriesValue X δ (F.expansion δ i) (j+2)) = (D i).E X δ k :=
      ((hr.jet_data hi hδ hx).2.2 _ hd).2 _ _ (by omega)
    constructor
    · rw [← hp j le_rfl,← Real.norm_eq_abs]
      exact hh.1
    intro e h
    have ht' : trunc j (fun k => coeff k ((D i).seriesValue X δ (F.expansion δ i) (j+2))) e =
        trunc j (fun k => (D i).E X δ k) e :=
      Finset.sum_congr rfl (fun k hk => congrArg (e^k • ·) (hp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
    rw [← ht',← Real.norm_eq_abs]
    exact hh.2 e h
  refine ⟨max 1 D₀,lt_max_of_lt_left one_pos,fun i hi =>
    (he i hi).1.trans (le_max_right ..),C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with e ht' i hi hz
  have hh := (he i hi).2 e ht'
  have ht'' : trunc j (fun k => (D i).E X δ k) e = (D i).incidentAt X δ j e := by
    unfold trunc
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · rfl
    intro k hk hn
    have hs' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hn
    simp only [hz k hs',smul_zero]
  exact ht'' ▸ hh

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
