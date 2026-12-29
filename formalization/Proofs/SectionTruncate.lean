module

public import Statement
public import Proofs.SectionOrder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Truncations at a common order on every short section -/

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

variable {l : ℝ}

theorem in_strip (hx : Stop X H.r) (hl : (D i).Short X l) : (D i).early l ⊆ H.strip i :=
  Icc_subset_Icc_right (add_le_add_right
    ((hl.identity (right_mem_Icc.mpr hl.pos.le)).symm.le.trans (hx.2.1 hl.pos.le).2) _)

theorem uniform_rows (hδ : H.Tiny δ) (hx : Stop X H.r) (j : ℕ) :
    ∃ C > 0, Small fun e => ∀ i ∈ K, ∀ l, (D i).Short X l →
      (D i).RowBounds X δ l (F.expansion δ i) j e C := by
  have hh := F.expansion_jets hδ hx
  let a := fun i k => (F.expansion δ i).α (k+1)
  have hu (k) : All K H.strip (fun i => a i k) := (hh _).2
  obtain ⟨L,hL,herr⟩ := F.residual_order hδ hx (j+2)
  obtain ⟨C,hr,hb,hc,hl⟩ := ((close_poly (p := fun i => (F.expansion δ i).row)
    (fun k => (hh k).1) (j+1)).and ((bounded_poly (p := a) hu (j+1)).and
    ((close_poly (p := a) hu j).and (eventually_ge_atTop L)))).exists
  refine ⟨C,hL.trans_le hl,?_⟩
  filter_upwards [herr,Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT H.radius]
    with e he he₁ he₂ i hi l hs
  have hI := in_strip hx hs
  have hf := F.formalExpansion hi hδ hx
  have hg := F.germ hi hδ hx
  have ht : e ∈ Ico 0 H.r := ⟨he₂.1.le,he₂.2⟩
  refine ⟨hL.trans_le hl,⟨he₁.1,he₁.2.le⟩,fun k => (hf.rows k).mono hI,
    fun k => (hf.rates k).mono hI,fun x ha =>
      (hf.init _ (hI ha)).2.trans (hg.speed_eq _ (hI ha)),?_,?_,?_,?_⟩
  · intro x ha
    rw [← (hf.init x (hI ha)).1]
    exact hr i hi x (hI ha) e ht
  · intro x ha
    rw [← Real.norm_eq_abs]
    exact hb i hi x (hI ha) e ⟨(neg_lt_zero.mpr H.radius).trans he₂.1,he₂.2⟩
  · intro x ha
    have hd : HasDerivAt (F.model i δ x) ((D i).A₁ δ x) 0 :=
      ReturnLaws.Flow.fst_deriv (ReturnLaws.Flow.snd_deriv
        (F.curve_deriv hi hδ hx (hg.regular (hI ha)).1))
    have ha' : a i 0 x = (D i).transport δ x := hf.first_rate (hI ha) (H.unique i) hd
    rw [← ha',← Real.norm_eq_abs]
    exact hc i hi x (hI ha) e ht
  intro x ha
  have hw := he _ hi x (hI ha)
  have hE := F.model_eq hi hδ hx (hg.regular (hI ha)).1 (Ioo_subset_Icc_self he₂)
  simp only [Adjoint.residual,hE] at hw ⊢
  exact hw.trans (mul_le_mul_of_nonneg_right hl (pow_pos he₁.1 _).le)

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
