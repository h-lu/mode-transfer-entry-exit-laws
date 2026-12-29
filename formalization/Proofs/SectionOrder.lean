module

public import Statement
public import Proofs.SectionSeries
public import Proofs.AdjointTruncate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One remainder constant for all members of the family -/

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

theorem residual_order (hδ : H.Tiny δ) (hx : Stop X H.r) (k : ℕ) :
    ∃ C > 0, Small fun e => ∀ i ∈ K, ∀ x ∈ H.strip i,
      ‖residual (F.model i δ) (F.expansion δ i) k x e‖ ≤ C*e^(k+1) := by
  have hh := F.expansion_jets hδ hx
  have hc := residual_jets (T := F.expansion δ) (k := k) H.zone.opened.uniqueDiffOn
    (timeRect H) (F.modelJets hδ hx) (fun j _ => (hh j).1) (fun j _ => (hh j).2)
  obtain ⟨C,hC,ht⟩ := SectionJet.taylor hc
    (Ioo_mem_nhds (neg_lt_zero.mpr H.radius) H.radius) k
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with e he i hi x ha
  have hz : trunc k (fun j => coeff j (residual (F.model i δ) (F.expansion δ i) k x)) e = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp only [show coeff j (residual (F.model i δ) (F.expansion δ i) k x) = 0 from
        (F.formalExpansion hi hδ hx).cancel ha (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        smul_zero]
  simpa only [hz,sub_zero] using he i hi x ha

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {p : Vec q → ℕ → ℝ → B}

theorem bounded_poly (h : ∀ j, All K H.strip (fun i => p i j)) (k : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ i ∈ K, ∀ x ∈ H.strip i, ∀ e ∈ H.zone.params,
      ‖poly (p i) k x e‖ ≤ C := by
  obtain ⟨C,_,hc⟩ := (polynomial (p := p) (k := k) H.zone.opened.uniqueDiffOn
    (timeRect H) (fun j _ => h j)).bound
  filter_upwards [eventually_ge_atTop C] with L hl i hi x hh e he
  exact (hc i hi (x,e) ⟨hh,he⟩).trans hl

theorem close_poly (h : ∀ j, All K H.strip (fun i => p i j)) (k : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ i ∈ K, ∀ x ∈ H.strip i, ∀ e ∈ Ico 0 H.r,
      ‖poly (p i) (k+1) x e - p i 0 x‖ ≤ C*e := by
  filter_upwards [bounded_poly (H := H) (p := fun i j => p i (j+1)) (fun j => h _) k]
    with C hc i hi x hh e he
  rw [poly_split,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.1,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hc i hi x hh e ⟨(neg_lt_zero.mpr H.radius).trans_le he.1,he.2⟩) he.1

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
