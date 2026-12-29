module

public import Statement
public import Proofs.EntryWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Variation of constants for the normalized entrance state, uniformly up to the short section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
namespace Gauge
open Layer
variable {F : H.Walk (Stop.reflect X H.r)} {f : ℝ → Vec n} {N : ℝ}
namespace Walk.Agrees
variable (ha : F.Agrees i δ e l W Y)
include ha

theorem compare (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) (ht : t ∈ (D i).early l) :
    let P := D i
    ‖weighted e P.S Y t - Arc.plain P X δ e t P.a (δ • P.θ)‖ ≤
      LinearStage.bound M * (C*(2*H.r)*H.r)/H.μ := by
  have hp := R.base.entry _ hi
  have hm := LinearStage.positive hM.data.pos
  have hu := H.radius
  have hc := hf.size
  have hs := hl.regular hp
  have hd := hf.driven.restrict (b := (D i).v) (s := (D i).a) (t := t)
    (Icc_subset_Icc_right (hs ht).1.2)
  have hw : Y (D i).a = δ • (D i).θ := by
    simpa only [mul_zero,add_zero,F.start_y] using
      (ha _ (left_mem_Icc.mpr (div_pos hl.pos he.1).le)).2
  have hi' : weighted e (D i).S Y (D i).a = δ • (D i).θ := by simp [weighted,S,hw]
  dsimp only
  rw [← hi']
  refine hd.decreasing ht.1 he.1 H.damping (by positivity)
    (fun x hx' => hv.S_diff ⟨hx'.1,hx'.2.trans (hs ht).1.2⟩ (hs ht).1) ?_
  intro x hxt
  have hz := hM.uniform hxt.2 ((Icc_subset_Icc hxt.1 ht.2).trans hs)
  rw [mul_assoc]
  exact (ContinuousLinearMap.le_of_opNorm_le _ hz _).trans
    (mul_le_mul_of_nonneg_left (ha.source hr hi hδ hx hl he hf
      (Icc_subset_Icc_right ht.2 hxt)) hm.le)

theorem bounded (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) (ht : t ∈ (D i).early l) :
    ‖weighted e (D i).S Y t‖ ≤
      LinearStage.bound M * (C*(2*H.r)*H.r)/H.μ + LinearStage.bound M * δ := by
  have hp := R.base.entry _ hi
  have hg := hM.uniform ht.1 ((Icc_subset_Icc_right ht.2).trans (hl.regular hp))
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (ha.compare hr hi hδ hx hl he hf hM hv ht) ?_
  simpa only [norm_smul,hp.unit,mul_one,Real.norm_of_nonneg hδ.1.le] using
    (ContinuousLinearMap.le_of_opNorm_le _ hg (δ • (D i).θ))

theorem end_bound (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) :
    let P := D i
    ‖weighted e (P.action e) Y (P.a+l)‖ ≤
      LinearStage.bound M * (C*(2*H.r)*H.r)/H.μ + LinearStage.bound M * δ ∧
    ‖W (P.a+l) - P.star X δ e‖ ≤ Real.exp (-(H.μ*l)/e) := by
  have ht := hl.start_mem.1
  have hp := R.base.entry _ hi
  refine ⟨?_,?_⟩
  · have hw : (D i).action e ((D i).a+l) = (D i).S ((D i).a+l) :=
      hv.regular hp ht (hl.regular hp)
    unfold weighted
    rw [hw]
    exact ha.bounded hr hi hδ hx hl he hf hM hv (right_mem_Icc.mpr ht)
  have hh := ha.tracking hi hδ (hr.stop hx) (Ioc_subset_Icc_self he)
    (right_mem_Icc.mpr (div_pos hl.pos he.1).le)
  rw [mul_div_cancel₀ _ he.1.ne',← mul_div_assoc,neg_mul] at hh
  exact hh.trans (mul_le_of_le_one_left (Real.exp_pos _).le
    ((mul_le_of_le_one_left H.radius.le (he.2.trans H.small)).trans H.small))

end Walk.Agrees

end Gauge
end Plant
end Passage
end ReturnLaws
