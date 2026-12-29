module

public import Statement
public import Proofs.GapPieces

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds for the actual coefficients before any spectral projection -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}

structure Expansion (P : Passage n d m) (X : ℝ → ℝ) (δ e M : ℝ) : Prop where
  large : 1 ≤ M
  size : P.v-P.a ≤ M
  small : e ∈ Ioc (0:ℝ) 1
  rate : ContinuousOn P.lam (Icc P.a P.v)
  corr : ContinuousOn (P.A₁ δ) (Icc P.a P.v)
  clock : ContinuousOn (P.k₁ δ) (Icc P.a P.v)
  flow : Evolves (P.A X δ e) e P.a P.v
  shift : ‖P.star X δ e - P.w₀ - e • P.shift δ‖ ≤ M*e^2
  first : ∀ x ∈ Icc P.a P.v, ‖P.A₁ δ x‖ ≤ M ∧ |P.k₁ δ x| ≤ M
  change : ∀ x ∈ Icc P.a P.v, ‖P.A X δ e x - P.A₀ x‖ ≤ M*e
  second : ∀ x ∈ Icc P.a P.v, ‖P.A X δ e x - P.A₀ x - e • P.A₁ δ x‖ ≤ M*e^2 ∧
    |P.k x (P.star X δ e) 0 e - P.k₀ x - e*P.k₁ δ x| ≤ M*e^2

namespace Plant.Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}

theorem expansion (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∀ᶠ M : ℝ in atTop, Small fun e => ∀ i ∈ K, (D i).Expansion X δ e M := by
  obtain ⟨F⟩ := H.walk hx
  obtain ⟨L,_,hL⟩ := R.base.width
  obtain ⟨A,_,hA⟩ := F.first_bound hδ hx
  obtain ⟨B,_,hB⟩ := F.increment hδ hx
  obtain ⟨C,_,hC⟩ := F.taylor hδ hx
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop L,eventually_ge_atTop A,
    eventually_ge_atTop B,eventually_ge_atTop C] with M hm hl ha hb hc
  filter_upwards [Ioo_mem_nhdsGT (half_pos H.radius)] with e he i hi
  have hp : e ∈ Ioc 0 (H.r/2) := ⟨he.1,he.2.le⟩
  have he' := H.in_right (Ioo_subset_Icc_self he)
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg e)
  have hd := F.corrections_cont hi hδ hx
  refine ⟨hm,(hL i hi).trans hl,⟨he.1,he'.2.trans H.small⟩,R.base.cont_lam hi,hd.1,hd.2,
    F.evolves hi hδ hx he', (hC _ hp i hi).1.trans ht,?_,?_,?_⟩
  · exact fun _ hs => ⟨((hA i hi).2 _ hs).1.trans ha,((hA i hi).2 _ hs).2.trans ha⟩
  · exact fun _ hs => ((hB _ hp i hi).2 _ hs).1.trans (mul_le_mul_of_nonneg_right hb he.1.le)
  exact fun _ hs => ⟨((hC _ hp i hi).2 _ hs).1.trans ht,((hC _ hp i hi).2 _ hs).2.trans ht⟩

end Plant.Gauge

namespace Expansion

def normalized (P : Passage n d m) (X : ℝ → ℝ) (δ e t : ℝ) :=
  (1/e) • (P.A X δ e t - P.A₀ t)

variable (h : P.Expansion X δ e M)
include h

theorem pos : 0 < M := one_pos.trans_le h.large

theorem bound (ht : t ∈ Icc P.a P.v) : ‖normalized P X δ e t‖ ≤ M := by
  have he := h.small.1
  rw [normalized,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (h.change _ ht) (by positivity : 0 ≤ 1/e)).trans
  exact le_of_eq (by field_simp)

theorem error (ht : t ∈ Icc P.a P.v) :
    ‖normalized P X δ e t - P.A₁ δ t‖ ≤ M*e := by
  have he := h.small.1
  have hh := mul_le_mul_of_nonneg_left (h.second _ ht).1 (by positivity : 0 ≤ 1/e)
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ 1/e),← norm_smul,smul_sub,smul_smul,
    one_div_mul_cancel he.ne',one_smul] at hh
  exact hh.trans_eq (by rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1/e)]; field_simp)

end Expansion

end Passage
end ReturnLaws
