module

public import Statement
public import Proofs.EntrySections

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The physical entrance clock integral on every compatible short interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

theorem clock_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (he : e ∈ Ioc 0 H.r)
    (hl : (D i).Short X l) (ha : F.Agrees i δ e l W Y) :
    let P := D i
    (∫ x in P.a..P.a+l, P.k x (W x) (Y x) e - P.k x (P.star X δ e) 0 e)/e =
      ∫ t in (0:ℝ)..l/e, F.delay δ i t e := by
  let P := D i
  let f := fun x => P.k x (W x) (Y x) e - P.k x (P.star X δ e) 0 e
  have hh := Layer.affine f P.a he.1 (l/e)
  rw [mul_div_cancel₀ _ he.1.ne',smul_eq_mul,← div_eq_inv_mul] at hh
  refine hh.symm.trans (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le (div_pos hl.pos he.1).le]
  intro t ht
  dsimp only [f,P]
  rw [F.delay_eq hi hδ hx (Ioc_subset_Icc_self he) ht.1,hl.at_time he.1 ht,
    (ha _ ht).1,(ha _ ht).2]

theorem clock_error (hδ : H.Tiny δ) (hx : Stop X H.r) (hl : 0 < l) :
    ∃ C > 0, Small fun e => ∀ i ∈ K,
      |(∫ t in (0:ℝ)..l/e, F.delay δ i t e) - (D i).Jin δ| ≤ C*e := by
  have hd := F.delay_decays hδ hx
  obtain ⟨A,hA,hw⟩ := hd.uniform 0
  rw [nth_zero] at hw
  obtain ⟨B,hB,hb⟩ := F.clock_full hδ hx
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos H.radius),
    ScaleLimit.linear (mul_pos H.damping hl) (A/H.μ)] with e he hu i hi
  have he' := H.right_zone (Ioo_subset_Icc_self he)
  have ht := (hd.controlled hi).integrable_on (le_refl 0) he' 0
  rw [variation_zero] at ht
  have h₀ : 0 ≤ l/e := (div_pos hl he.1).le
  have hh := Layer.cutoff_error h₀ H.damping ht
    (fun s hs => hw i hi s (h₀.trans hs) e he')
  rw [← mul_div_assoc,neg_mul,Real.norm_eq_abs] at hh
  have hb' := hb e ⟨he.1,he.2.le⟩ i hi
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (suffix (F.delay δ) i 0 e) _).trans (add_le_add (hh.trans hu) hb')

theorem clock_section (hδ : H.Tiny δ) (hx : Stop X H.r) (hl : 0 < l) :
    ∃ C > 0, Small fun e => ∀ i ∈ K, (D i).Short X l →
      ∀ W Y, F.Agrees i δ e l W Y →
        let P := D i
        |(∫ x in P.a..P.a+l, P.k x (W x) (Y x) e - P.k x (P.star X δ e) 0 e)/e -
          P.Jin δ| ≤ C*e := by
  obtain ⟨C,hC,hb⟩ := F.clock_error hδ hx hl
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT H.radius,hb] with e he hw i hi hs W Y ha
  dsimp only
  rw [F.clock_eq hi hδ hx ⟨he.1,he.2.le⟩ hs ha]
  exact hw i hi

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
