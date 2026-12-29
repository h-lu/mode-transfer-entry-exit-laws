module

public import Statement
public import Proofs.SmoothWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Transfer at fixed detuning with a bounded continuous perturbation -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}

theorem gaussian_increment {g : ℝ → ℂ} (he : 0 < e) (hs : s ≤ x) (ha : 0 ≤ A)
    (hd : ∀ t ∈ Icc s x, ∃ p, HasDerivWithinAt g p (Icc s x) t ∧
      ‖p‖ ≤ A * φ ((t-x)/Real.sqrt e)) :
    ‖g x - g s‖ ≤ A * (Real.sqrt e * N) := by
  have h := norm_increment (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
    (r := fun t => A*φ ((t-x)/Real.sqrt e)) (continuousOn_const.mul
      (cont.comp_continuousOn (by fun_prop))) hd
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mass he _ _ _) ha)

theorem weighted_integral {B : ℝ} (he : 0 < e) (ha : 0 ≤ A) :
    (∫ t in s..x, A*‖weight e t‖ + B) ≤ A*(Real.sqrt e*N)+(x-s)*B := by
  rw [intervalIntegral.integral_add ((continuous_const.fun_mul (weight_cont e).norm).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (weight_mass he _ _) ha) le_rfl

namespace Estimate
variable (h : Estimate D e M Y)
include h

theorem incoming (hx : x ∈ Jl) (hu : ∀ t ∈ Jl, ‖Y t 0‖ ≤ A) :
    ‖Y x 1‖ ≤ M*A*(Real.sqrt e*N) := by
  have hi : Icc (-2:ℝ) x ⊆ Jl := Icc_subset_Icc_right hx.2
  have hA := (norm_nonneg _).trans (hu x hx)
  have hm := h.size
  have hc := gaussian_increment (g := transfer e Y) h.pos hx.1
    (show 0 ≤ ‖weight e x‖ * (M*A) by positivity) (fun t ht => by
      have ht' := left_sub (hi ht)
      refine ⟨_,(h.dV ht').mono (hi.trans left_sub),?_⟩
      rw [norm_mul,norm_mul,mul_assoc]
      apply (mul_le_mul (weight_le h.pos ht.2 hx.2)
        (mul_le_mul (h.bound.2.2 t ht').2 (hu t (hi ht)) (norm_nonneg _) hm.le)
        (by positivity) (mul_nonneg (pos _).le (norm_nonneg _))).trans
      exact le_of_eq (by ring))
  rw [transfer,transfer,h.line.1,pair_snd,mul_zero,sub_zero,norm_mul,mul_assoc ‖weight e x‖] at hc
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (exp_ne_zero _))).mp hc

theorem left_deviation (hx : x ∈ Jl) (hu : ∀ t ∈ Jl, ‖Y t 0‖ ≤ A) :
    ‖Y x 0 - 1‖ ≤ 2*M^2*N*Real.sqrt e*A := by
  have hA := (norm_nonneg _).trans (hu x hx)
  have hm := h.size
  have he := h.pos
  have hn := N_pos
  have hh := norm_increment (f := fun t => Y t 0)
    (left_mem_Icc.mpr (show (-2:ℝ) ≤ 0 by norm_num)) hx hx.1
    (continuousOn_const (c := M*(M*A*(Real.sqrt e*N)))) (fun t ht =>
      ⟨_,(h.du (left_sub ht)).mono left_sub,by
        rw [norm_mul]
        exact mul_le_mul (h.bound.2.2 t (left_sub ht)).1 (h.incoming ht hu) (norm_nonneg _) hm.le⟩)
  rw [h.line.1,pair_fst,intervalIntegral.integral_const,smul_eq_mul] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hx.2] : x- -2 ≤ 2)
    (by positivity))).trans_eq (by ring)

theorem left_bound (hx : x ∈ Jl) : ‖Y x 0‖ ≤ 2 := by
  obtain ⟨t,ht,ha⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero_left⟩ (h.cu.norm.mono left_sub)
  have hh := h.left_deviation ht (A := ‖Y t 0‖) (fun _ hy => ha hy)
  have hb := norm_le_norm_sub_add (Y t 0) 1
  rw [norm_one] at hb
  apply le_trans (show ‖Y x 0‖ ≤ ‖Y t 0‖ from ha hx)
  linarith only [hh,hb,mul_le_mul_of_nonneg_right h.smallness (norm_nonneg (Y t 0))]

theorem outgoing (hx : x ∈ Jr) (hv : ∀ t ∈ Jr, ‖transfer e Y t‖ ≤ A) :
    ‖weight e x * Y x 0 - weight e x * Y 0 0‖ ≤ M*A*(Real.sqrt e*N) := by
  have hi : Icc (0:ℝ) x ⊆ Jr := Icc_subset_Icc_right hx.2
  have hA := (norm_nonneg _).trans (hv x hx)
  have hm := h.size
  refine gaussian_increment (g := fun t => weight e x * Y t 0) h.pos hx.1 (by positivity) ?_
  intro t ht
  have ht' := right_sub (hi ht)
  refine ⟨_,((h.du ht').mono (hi.trans right_sub)).const_mul _,?_⟩
  rw [norm_mul,norm_mul]
  have hb := hv t (hi ht)
  rw [transfer,norm_mul] at hb
  calc
    _ ≤ φ ((t-x)/Real.sqrt e)*‖weight e t‖ * (M * ‖Y t 1‖) :=
      mul_le_mul (weight_ge h.pos ht.1 ht.2)
        (mul_le_mul_of_nonneg_right (h.bound.2.2 t ht').1 (norm_nonneg _))
        (by positivity) (mul_nonneg (pos _).le (norm_nonneg _))
    _ = M*(‖weight e t‖ * ‖Y t 1‖) * φ ((t-x)/Real.sqrt e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm.le) (pos _).le

theorem change (hx : x ∈ Jr) (hv : ∀ t ∈ Jr, ‖transfer e Y t‖ ≤ A) :
    ‖transfer e Y x - transfer e Y 0‖ ≤ 2*M*(Real.sqrt e*N)+5*M^2*N*Real.sqrt e*A := by
  have hA := (norm_nonneg _).trans (hv x hx)
  have hm := h.size
  have he := h.pos
  have hn := N_pos
  have hc : ContinuousOn (fun t => 2*M*‖weight e t‖ + M*(M*A*(Real.sqrt e*N))) Jr :=
    ((continuous_const.mul (weight_cont e).norm).add continuous_const).continuousOn
  apply (norm_increment zero_right hx hx.1 hc (fun t ht =>
    ⟨_,(h.dV (right_sub ht)).mono right_sub,?_⟩)).trans
  · apply (weighted_integral he (by positivity)).trans
    simp only [sub_zero]
    linarith only [mul_le_mul_of_nonneg_right hx.2
      (show 0 ≤ M*(M*A*(Real.sqrt e*N)) by positivity)]
  have hu : ‖weight e t * Y t 0‖ ≤ M*A*(Real.sqrt e*N)+‖weight e t‖*2 :=
    (norm_le_norm_sub_add _ _).trans
    (add_le_add (h.outgoing ht hv) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.left_bound zero_left) (norm_nonneg _)))
  rw [norm_mul,norm_mul,mul_right_comm,← norm_mul]
  exact (mul_le_mul hu (h.bound.2.2 t (right_sub ht)).2 (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem right_bound (hx : x ∈ Jr) : ‖transfer e Y x‖ ≤ 8*M*N*Real.sqrt e := by
  obtain ⟨t,ht,ha⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero_right⟩ (h.cV.norm.mono right_sub)
  have hh := h.change ht (A := ‖transfer e Y t‖) (fun _ hy => ha hy)
  have hb := norm_le_norm_sub_add (transfer e Y t) (transfer e Y 0)
  have he := h.incoming zero_left (fun _ hx => h.left_bound hx)
  have hc : transfer e Y 0 = Y 0 1 := by simp [transfer,weight,f]
  rw [hc] at hb hh
  apply le_trans (show ‖transfer e Y x‖ ≤ ‖transfer e Y t‖ from ha hx)
  linarith only [hh,hb,he,mul_le_mul_of_nonneg_right h.smallness (norm_nonneg (transfer e Y t))]

theorem weighted_error (ht : t ∈ J) :
    ‖weight e t * Y t 0 - weight e t‖ ≤
      4*M^2*N*Real.sqrt e*‖weight e t‖ + 8*M^2*N^2*e := by
  have he := h.pos
  have hm := h.size
  have hn := N_pos
  have hw (x) (hx : x ∈ Jl) :
      ‖weight e t * Y x 0 - weight e t‖ ≤ 4*M^2*N*Real.sqrt e*‖weight e t‖ := by
    have hh := h.left_deviation hx (fun _ hy => h.left_bound hy)
    rw [← mul_sub_one,norm_mul]
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
  rcases le_total t 0 with h'|h'
  · exact (hw _ ⟨ht.1,h'⟩).trans (le_add_of_nonneg_right (by positivity))
  have h₁ := h.outgoing (x := t) ⟨h',ht.2⟩ (fun _ hy => h.right_bound hy)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (weight e t * Y 0 0) _).trans
  rw [add_comm _ (8*M^2*N^2*e)]
  refine add_le_add (h₁.trans_eq ?_) (hw 0 zero_left)
  linear_combination 8*M^2*N^2 * Real.sq_sqrt he.le

theorem transfer_error :
    ‖transfer e Y 5 - ∫ t in (-2:ℝ)..5, weight e t * D.C t‖ ≤ 60*M^3*N^2*e := by
  have he := h.pos
  have hm := h.size
  have hn := N_pos
  have hc : ContinuousOn (fun t => 4*M^3*N*Real.sqrt e*‖weight e t‖ + 8*M^3*N^2*e) J :=
    ((continuous_const.mul (weight_cont e).norm).add continuous_const).continuousOn
  have hh := norm_residual (f := transfer e Y) (F := fun t => weight e t * D.C t)
    minus_two five (by norm_num) ((weight_cont e).continuousOn.mul h.bound.2.1) hc
    (fun t ht => ⟨_,h.dV ht,by
      rw [show weight e t * D.C t * Y t 0 - weight e t * D.C t =
        (weight e t * Y t 0 - weight e t)*D.C t by ring,norm_mul]
      exact (mul_le_mul (h.weighted_error ht) (h.bound.2.2 t ht).2
        (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩)
  rw [show transfer e Y (-2) = 0 by simp [transfer,h.line.1],sub_zero] at hh
  apply (hh.trans (weighted_integral he (by positivity))).trans_eq
  linear_combination 4*M^3*N^2 * Real.sq_sqrt he.le

end Estimate
end Oscillator.Prescribe
end ReturnLaws
