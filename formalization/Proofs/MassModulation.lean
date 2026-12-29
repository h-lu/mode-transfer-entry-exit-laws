module

public import Statement
public import Proofs.MassScale
public import Proofs.ContactClock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The change of density under the contact coordinate -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}
open Moving

def modifier (S : Shot s) (e t : ℝ) :=
  S.D.P.R S.D.n e t ^ S.D.p * deriv S.D.X t

structure Chart (S : Shot s) (e K : ℝ) : Prop where
  large : 1 ≤ K
  radius : ∀ t ∈ Icc (-S.T₁) S.T₁, S.D.P.R S.D.n e t ^ S.D.p ≤ K
  pos : ∀ t ∈ Icc (-S.T₁) S.T₁, 0 < S.modifier e t
  inv : ∀ t ∈ Icc (-S.T₁) S.T₁, (S.modifier e t)⁻¹ ≤ K
  bound : ∀ t ∈ Icc (-S.T₁) S.T₁, S.modifier e t ≤ K
  near : ∀ t ∈ Icc (-S.T₁) S.T₁, |S.modifier e t - 1| ≤ K*|t|
  base : ∀ t ∈ Icc (-S.T₁) S.T₁, |S.D.X t - S.D.P.b| ≤ K*|t|

theorem Stage.charts (h : S.Stage) : ∃ K > 0, Small fun e => S.Chart e K := by
  let W := fun t => S.D.P.reference (S.D.X t) ^ S.D.p
  let V := fun t => W t * deriv S.D.X t
  have hw (x) (hx : x ∈ Icc (-S.T₁) S.T₁) :
      JetClose 1 (fun e t => S.D.P.R S.D.n e t ^ S.D.p) W x :=
    (h.regular.R_close h.admissible.2.1 h.coord hx 1).map (H := fun u => u^S.D.p) (by fun_prop)
  have hv (x) (hx : x ∈ Icc (-S.T₁) S.T₁) : JetClose 1 S.modifier V x :=
    (hw _ hx).smul (JetClose.fixed (g := deriv S.D.X)
      (cd_deriv (h.coord.1.at_point hx) (by simp)))
  have hi (x) (hx : x ∈ Icc (-S.T₁) S.T₁) :
      JetClose 1 (fun e y => (S.modifier e y)⁻¹) (fun y => (V y)⁻¹) x := by
    have hp : 0 < V x := mul_pos (pow_pos (Real.exp_pos _) _) (h.coord.2.2.2.2 _ hx).2.1
    exact (hv _ hx).map (H := fun u => u⁻¹) (contDiffAt_id.inv hp.ne')
  obtain ⟨A,hA,ha⟩ := jet_bounded hw
  obtain ⟨B,hB,hb⟩ := jet_bounded hv
  obtain ⟨C,hC,hc⟩ := jet_bounded hi
  obtain ⟨L,hL,hl⟩ := h.coord.lip
  obtain ⟨_,_,hh⟩ := h.regular.height h.admissible.2.1 h.pos h.length h.coord 0
  let K := A+B+C+L
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, by linarith, ?_⟩
  filter_upwards [ha,hb,hc,hh] with e hea heb hec heh
  have h₀ : (0 : ℝ) ∈ Icc (-S.T₁) S.T₁ := ⟨neg_nonpos.mpr h.length.le,h.length.le⟩
  have hm : S.modifier e 0 = 1 := by
    rw [modifier,heh.2.2.2.1,h.coord.2.2.1,one_pow,one_mul]
  refine ⟨hK,?_,?_,?_,?_,?_,?_⟩ <;> intro t ht
  · have h' := (hea _ ht).2 0 (by decide)
    simp only [iteratedDeriv_zero,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (by dsimp [K]; linarith))
  · exact mul_pos (pow_pos (heh.2.2.2.2.1 _ ht).1 _) (h.coord.2.2.2.2 _ ht).2.1
  · have h' := (hec _ ht).2 0 (by decide)
    simp only [iteratedDeriv_zero,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (by dsimp [K]; linarith))
  · have h' := (heb _ ht).2 0 (by decide)
    simp only [iteratedDeriv_zero,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (by dsimp [K]; linarith))
  · have hd (x) (hx : x ∈ Icc (-S.T₁) S.T₁) : ‖deriv (S.modifier e) x‖ ≤ K := by
      have h' := (heb _ hx).2 1 le_rfl
      rw [iteratedDeriv_one] at h'
      exact h'.trans (by dsimp [K]; linarith)
    simpa only [hm,sub_zero,Real.norm_eq_abs] using
      (convex_Icc (-S.T₁) S.T₁).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (heb x hx).1.differentiableAt (by simp)) hd h₀ ht
  · have h' := hl _ ht _ h₀
    change |S.D.X t - S.D.X 0| ≤ L * |t-0| at h'
    rw [h.coord.2.1,sub_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _))

end Shot
end ReturnLaws
