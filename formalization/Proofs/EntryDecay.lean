module

public import Statement
public import Proofs.EntryWalk

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Stability for all nonnegative times and the true terminal displacement -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
namespace Walk
variable (F : H.Walk X)

theorem coarse (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, F.distance i δ e s ≤ H.r) :
    ‖F.Y i δ e t‖ ≤ 2*H.M*δ * Real.exp (-H.μ*t) :=
  (F.fast hi hδ he ht hh).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [H.start hi,H.damping]) ht))
    (by have := H.Mpos; have := hδ.1; positivity))

theorem drift (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, F.distance i δ e s ≤ H.r) :
    ‖F.W i δ e t - (D i).w₀‖ ≤ |e| * (H.L*(2*H.M*δ))/H.μ := by
  rw [← F.start_w i δ e]
  have := hδ.1
  have := H.Mpos
  have := H.Lpos
  apply Layer.drift ht H.damping (by positivity) (F.rhs_cont i δ e).fst.continuousOn
    (fun s _ => F.w_deriv i δ e s)
  intro s hs
  apply (H.slow i (loc X (D i) e s) e (F.W i δ e s) (F.Y i δ e s)).trans
  rw [mul_assoc,mul_assoc H.L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (F.coarse hi hδ he hs.1 (fun _ hu => hh _ (Icc_subset_Icc_right hs.2 hu))) H.Lpos.le)
    (abs_nonneg _)

theorem interior (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    F.distance i δ e t < H.r := by
  have hd := hδ.1
  have hm := H.Mpos
  have hl := H.Lpos
  have hu := H.damping
  by_contra! h
  have h₀ : F.distance i δ e 0 < H.r := by
    simpa only [distance,F.start_w,F.start_y,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
      (R.base.entry i hi).unit,mul_one,sub_self,norm_zero,max_eq_right hd.le] using hδ.2.1
  obtain ⟨x,hx,heq,hx'⟩ := first_equality ht (F.distance_cont i δ e).continuousOn h₀ h
  have hh (s) (hs : s ∈ Icc 0 x) : F.distance i δ e s ≤ H.r := by
    rcases hs.2.eq_or_lt with rfl|hs'
    · exact heq.le
    exact (hx' _ ⟨hs.1,hs'⟩).le
  suffices F.distance i δ e x < H.r from heq.not_lt this
  apply max_lt
  · apply (F.drift hi hδ he hx.1.le hh).trans_lt
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_left (by positivity) (he.trans H.small)).trans_lt hδ.2.2.2
  apply (F.coarse hi hδ he hx.1.le hh).trans_lt
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hx.1.le))).trans_lt hδ.2.2.1

theorem decay (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖F.Y i δ e t‖ ≤ 2*H.M*δ * Real.exp (((D i).lam (D i).a + H.μ)*t) :=
  F.fast hi hδ he ht fun _ hs => (F.interior hi hδ he hs.1).le

theorem damped (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖F.Y i δ e t‖ ≤ 2*H.M*δ * Real.exp (-H.μ*t) :=
  F.coarse hi hδ he ht fun _ hs => (F.interior hi hδ he hs.1).le

def terminal (i : Vec q) (δ e : ℝ) := limUnder atTop (F.W i δ e)

theorem w_rate (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖(R.pulse (F.args i δ e t)).1‖ ≤
      |e| * (H.L*(2*H.M*δ)) * Real.exp (((D i).lam (D i).a + H.μ)*t) := by
  apply (H.slow i (loc X (D i) e t) e (F.W i δ e t) (F.Y i δ e t)).trans
  rw [mul_assoc,mul_assoc H.L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (F.decay hi hδ he ht) H.Lpos.le) (abs_nonneg _)

theorem w_limit (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) :
    Tendsto (F.W i δ e) atTop (𝓝 (F.terminal i δ e)) ∧
    ∀ t ≥ 0, (∫ s in Ici t, (R.pulse (F.args i δ e s)).1) =
      F.terminal i δ e - F.W i δ e t := by
  have hd : 0 < -((D i).lam (D i).a + H.μ) := by linarith only [H.start hi,H.damping]
  apply Layer.limit (fun t _ => F.w_deriv i δ e t)
  apply Layer.integrable hd (F.rhs_cont i δ e).fst.continuousOn (C := |e| * (H.L*(2*H.M*δ)))
  intro t ht
  rw [neg_neg]
  exact F.w_rate hi hδ he ht

theorem w_tail (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖F.W i δ e t - F.terminal i δ e‖ ≤
      |e| * (H.L*(2*H.M*δ))/H.μ * Real.exp (((D i).lam (D i).a + H.μ)*t) := by
  have hd : H.μ ≤ -((D i).lam (D i).a + H.μ) := by linarith only [H.start hi,H.damping]
  rw [norm_sub_rev,← (F.w_limit hi hδ he).2 t ht]
  apply (Layer.tail (C := |e| * (H.L*(2*H.M*δ))) (H.damping.trans_le hd)
    (fun s hs => by rw [neg_neg]; exact F.w_rate hi hδ he (ht.trans hs))).trans
  rw [neg_neg]
  have := H.Mpos
  have := H.Lpos
  have := hδ.1
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) H.damping hd)
    (Real.exp_pos _).le

theorem zero_w (hi : i ∈ K) (hδ : H.Tiny δ) (ht : 0 ≤ t) :
    F.W i δ 0 t = (D i).w₀ := by
  have he : |(0:ℝ)| ≤ H.r := by simpa using H.radius.le
  have hf := F.drift hi hδ he ht fun _ hs => (F.interior hi hδ he hs.1).le
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hf) (norm_nonneg _)))

theorem zero_terminal (hi : i ∈ K) (hδ : H.Tiny δ) :
    F.terminal i δ 0 = (D i).w₀ := by
  have he : |(0:ℝ)| ≤ H.r := by simpa using H.radius.le
  exact tendsto_nhds_unique (F.w_limit hi hδ he).1
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht => (F.zero_w hi hδ ht).symm))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
