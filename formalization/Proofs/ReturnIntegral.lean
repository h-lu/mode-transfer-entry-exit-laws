module

public import Statement
public import Proofs.ReturnAccumulate
public import Proofs.ReturnPosition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Evaluating the exit integral at an approximate logarithmic root -/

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

local notation "β₀" => (fun t => R.beam (α₀ t,σ*Ω t))
local notation "V₀" => (fun t => R.values i 0 t (Passage.w₀ (D i)) (β₀ t))
local notation "V₁" => (fun t => R.values i e t (W t) (Y t))

local notation "Λ" => (fun t => R.accumulated σ (α₀ t,Ω t))

local notation "ℓ" => (Plant.level R r δ σ (α₀ s))

def readCost (M δ : ℝ) := rateCost M + M * (M*reach M δ+2*spread M δ)

theorem read_pos (hm : 1 ≤ M) (δ : ℝ) : 0 < readCost M δ := by
  have := departure_pos hm
  have := spread_pos hm δ
  have := reach_pos (one_pos.trans_le hm) δ
  unfold readCost rateCost
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem end_rate (hb : R.PrimitiveBounds r M σ) :
    ‖Λ x - R.total r δ σ (α₀ s)‖ ≤ M * (M*reach M δ+2*spread M δ)*e := by
  have he := h.ray.step.1
  have hm := h.ray.pos
  have hr := reach_pos hm δ
  have hd := spread_pos h.ray.field.size δ
  have hu := h.ray.slot h.range h.amplitude
  have hv : (α₀ s,ℓ) ∈ slab K D r := ⟨h.hit.mem,Ioo_subset_Icc_self h.hit.root.1⟩
  apply (hb.full.lip _ hu _ hv).trans
  rw [← dist_eq_norm (α₀ x,Ω x),Prod.dist_eq,Real.dist_eq,dist_eq_norm]
  rw [mul_assoc M (M*reach M δ+2*spread M δ),add_mul]
  exact mul_le_mul_of_nonneg_left (max_le (h.sites.trans (le_add_of_nonneg_right (by positivity)))
    (h.level_error.trans (le_add_of_nonneg_left (by positivity)))) hm.le

theorem accumulated (hb : R.PrimitiveBounds r M σ) :
    ‖(∫ t in (D i).u..x, V₁ t) - e • R.total r δ σ (α₀ s)‖ ≤ readCost M δ*e^2 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (e • Λ x) _).trans
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg h.ray.step.1.le]
  exact (add_le_add (h.ray.accumulate hb h.room h.range h.amplitude)
    (mul_le_mul_of_nonneg_left (h.end_rate hb) h.ray.step.1.le)).trans_eq
      (by unfold readCost; ring)

theorem integrable : IntervalIntegrable V₁ volume (D i).u x :=
  (h.ray.rates_cont.mono (Ray.domain h.range)).intervalIntegrable_of_Icc h.range.1

theorem slow (hb : R.PrimitiveBounds r M σ) (ha : (D i).Expansion X δ e M) :
    ‖W x - (D i).w₀ - e • ((D i).shift δ + (D i).shiftOut δ s σ)‖ ≤ (readCost M δ+1+M)*e^2 := by
  let L := (ContinuousLinearMap.fst ℝ (Vec d) (Vec n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec d × Vec n))
  have he : (∫ t in (D i).u..x, V₁ t).2.1 = W x - W (D i).u := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (f' := fun t => (V₁ t).2.1)
      (a := (D i).u) (b := x)
      (fun t ht => (h.ray.actual t (uIcc_subset_Icc h.ray.side.u_mem h.range ht)).1)
      ((h.ray.rates_cont.snd.fst.mono (Ray.domain h.range)).intervalIntegrable_of_Icc h.range.1)
    exact (L.intervalIntegral_comp_comm h.integrable).symm.trans hh
  have hv := h.accumulated hb
  simp only [Prod.norm_def,max_le_iff,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst] at hv
  have hj := hv.2.1
  rw [he,← h.hit.shift] at hj
  have hw : ‖W (D i).u - (D i).star X δ e‖ ≤ e^2 :=
    h.ray.initial.symm ▸ (h.ray.near _ h.ray.side.u_mem).2.1
  have hc := (norm_add_le ..).trans (add_le_add hj hw)
  have ht := (norm_add_le ..).trans (add_le_add hc ha.shift)
  refine le_trans (le_of_eq (congrArg norm ?_)) (ht.trans_eq (by ring))
  rw [smul_add]
  abel

theorem clock_change (hb : R.PrimitiveBounds r M σ) :
    |(∫ t in (D i).u..x, (V₁ t).1) - e*(D i).Jout δ s σ| ≤ readCost M δ*e^2 := by
  have he : (∫ t in (D i).u..x, (V₁ t).1) = (∫ t in (D i).u..x, V₁ t).1 :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec d × Vec n)).intervalIntegral_comp_comm h.integrable
  have hv := h.accumulated hb
  rw [Prod.norm_def,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,Real.norm_eq_abs] at hv
  rw [he,h.hit.clock]
  exact (max_le_iff.mp hv).1

end Aim
end Plant
end Passage
end ReturnLaws
