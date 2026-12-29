module

public import Statement
public import Proofs.TerminalLoss

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two-sided estimates on any terminal subinterval with the original weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

variable {f : ℝ → Vec n} {B : ℝ → Op n}

structure BandRun (P : Passage n d m) (γ e χ b M N U : ℝ) (Y f : ℝ → Vec n) : Prop where
  frame : P.EndFrame γ e M
  run : P.EndRun γ e b Y f
  pos : 0 ≤ N
  state : ∀ x ∈ Icc P.u b, ‖P.profile e χ Y x‖ ≤ U
  error : ∀ x ∈ Icc P.u b, ‖P.profile e χ f x‖ ≤ N*U

open EndFrame
namespace BandRun
variable (h : P.BandRun γ e χ b M N U Y f)
include h

theorem bound : 0 ≤ U := (norm_nonneg _).trans (h.state _ (left_mem_Icc.mpr h.run.last.1))

theorem backward (ht : t ∈ Icc P.u b) (hσ : |σ| = 1)
    (hc : 0 ≤ c) (hb : σ * P.component e χ Y b ≤ c) :
    σ * P.component e χ Y t ≤ c + fee M e N/γ * U := by
  have hs := Icc_subset_Icc_left (b := b) ht.1
  have hh := h.run
  have h₀ := h.frame
  have hp := hh.side
  have hg := (hh.lam.sub (hp.nu_cont.mono hh.sub)).mono hs
  rw [div_mul_eq_mul_div]
  apply scalar_backward (p := fun x => σ * P.component e χ Y x) ht.2 hh.pos h₀.gap hg
    (fun x hx => by rw [Pi.sub_apply]; linarith only [hp.upper (hh.sub (hs hx))]) _
    (mul_nonneg (fee_nonneg h₀.pos hh.pos h.pos) h.bound) hc hb
  intro x hx
  have hw := hs hx
  have hf := h₀.row_le (hh.sub hw) h.pos (h.state x hw) (h.error x hw)
  refine ⟨σ*(P.inverseWeight e χ x*P.rowError e Y f x),?_,?_⟩
  · apply (((hh.comp_deriv (χ := χ) hw).mono hs).const_mul σ).congr_deriv
    simp only [Pi.sub_apply]
    ring
  exact (abs_le.mp (by rwa [abs_mul,hσ,one_mul] :
    |σ*(P.inverseWeight e χ x*P.rowError e Y f x)| ≤ fee M e N*U)).1

theorem lead (ht : t ∈ Icc P.u b) :
    |P.component e χ Y t| ≤ |P.component e χ Y b| + fee M e N/γ * U := by
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    simpa only [neg_one_mul] using h.backward ht (show |(-1:ℝ)| = 1 by simp)
      (abs_nonneg (P.component e χ Y b)) (by rw [neg_one_mul]; exact neg_le_abs _)
  simpa only [one_mul] using h.backward ht abs_one (abs_nonneg (P.component e χ Y b))
    (by rw [one_mul]; exact le_abs_self _)

theorem forward (ht : t ∈ Icc P.u b) :
    ‖P.profile e χ (P.remainderCol Y) t‖ ≤ M * ‖P.profile e χ (P.remainderCol Y) P.u‖ +
      M * fee M e N/(γ/2) * U := by
  have hh := h.run
  have hp := hh.side
  have hf := h.frame
  have hm := hf.pos
  have he := hh.pos
  have hg := half_pos hf.gap
  have hu := h.bound
  have h₀ := fee_nonneg hm he h.pos
  rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hp.entry.1) with hn|hn
  · have hz : P.remainderCol Y t = 0 := (hp.spectral (hh.sub ht)).2.single hn.symm _
    rw [profile_norm,hz,norm_zero,mul_zero]
    positivity
  obtain ⟨B,hB,hq,hg'⟩ := hf.active hn
  have hd := (hh.per_driven hB hq).restrict (Icc_subset_Icc_right ht.2)
  have ht' := hh.sub ht
  have hb := hg' _ hp.u_mem _ ht'
  have hl : ‖normEvol B P.ν e t P.u‖ ≤ M := hb.trans
    (mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le)
        (div_nonneg (sub_nonneg.mpr ht.1) he.le))))
  rw [add_comm,div_mul_eq_mul_div]
  apply (norm_le_norm_sub_add _ (normEvol B P.ν e t P.u
    (P.profile e χ (P.remainderCol Y) P.u))).trans
  refine add_le_add (hd.past ht.1 he hg (by positivity)
    (fun _ hx => hp.logWeight_diff (Icc_subset_Icc_right ht'.2 hx) ht') ?_)
    (ContinuousLinearMap.le_of_opNorm_le _ hl _)
  intro x hx
  have hw := Icc_subset_Icc_right ht.2 hx
  have hz := h.frame.col_error (hh.sub hw) (h.state _ hw) (h.error _ hw)
  apply (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hg' _ (hh.sub hw) _ ⟨hx.2,ht'.2⟩)
    hz).trans_eq
  ring

theorem estimate (ht : t ∈ Icc P.u b) :
    ‖P.profile e χ Y t‖ ≤ |P.component e χ Y b| + M * ‖P.profile e χ (P.remainderCol Y) P.u‖ +
      EndFrame.loss M γ e N * U := by
  apply (h.frame.side.profile_size (h.run.sub ht)).trans
  exact (add_le_add (h.lead ht) (h.forward ht)).trans_eq (by unfold EndFrame.loss; ring)

end BandRun
end Passage
end ReturnLaws
