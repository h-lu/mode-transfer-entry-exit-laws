module

public import Statement
public import Proofs.RightTaylor
public import Proofs.LayerPrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Composition and finite-interval integration preserve one-sided Taylor agreement -/

set_option synthInstance.maxHeartbeats 180000
open Asymptotics
namespace Taylor
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g h : ℝ → E} {p q : ℝ → F} {j k m : ℕ} {e t r : ℝ}
namespace Same

theorem pair (h₁ : Same k f g) (h₂ : Same k p q) :
    Same k (fun e => (f e,p e)) (fun e => (g e,q e)) :=
  of_small (h₁.left.prodMk h₂.left) (h₁.right.prodMk h₂.right) (fun _ hj =>
    (h₁.small hj).prod_left (h₂.small hj))

theorem map (h : Same k f g) {φ : E → F} (hd : ContDiffAt ℝ ∞ φ (f 0)) :
    Same k (fun e => φ (f e)) (fun e => φ (g e)) := by
  have hd' := hd
  rw [h.origin] at hd'
  apply of_small (hd.comp _ h.left) (hd'.comp _ h.right)
  intro j hj
  obtain ⟨L,U,hU,hL⟩ := (hd.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hs : (fun e => φ (f e) - φ (g e)) =O[𝓝[>] 0] (fun e => f e - g e) := by
    apply IsBigO.of_bound (L:ℝ)
    have hU' := hU
    rw [h.origin] at hU'
    filter_upwards [(h.left.continuousAt.continuousWithinAt (s := Ioi 0)).eventually
      (eventually_mem_set.mpr hU),(h.right.continuousAt.continuousWithinAt (s := Ioi 0)).eventually
      (eventually_mem_set.mpr hU')] with e he hf
    rw [← dist_eq_norm,← dist_eq_norm]
    exact hL.dist_le_mul _ he _ hf
  exact hs.trans_isLittleO (h.small hj)

theorem map₂ (h₁ : Same k f g) (h₂ : Same k p q) {φ : E → F → G}
    (hd : ContDiffAt ℝ ∞ (Function.uncurry φ) (f 0,p 0)) :
    Same k (fun e => φ (f e) (p e)) (fun e => φ (g e) (q e)) :=
  (h₁.pair h₂).map hd

theorem sub (h₁ : Same k f g) {p q : ℝ → E} (h₂ : Same k p q) :
    Same k (fun e => f e - p e) (fun e => g e - q e) :=
  h₁.map₂ h₂ (φ := fun x y => x-y) (contDiffAt_fst.sub contDiffAt_snd)

theorem apply {l r : ℝ → (E →L[ℝ] F)} (h₁ : Same k l r) (h₂ : Same k f g) :
    Same k (fun e => l e (f e)) (fun e => r e (g e)) :=
  h₁.map₂ h₂ (φ := fun x y => x y) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem mul {a b c d : ℝ → ℝ} (h₁ : Same k a b) (h₂ : Same k c d) :
    Same k (fun e => a e * c e) (fun e => b e * d e) :=
  h₁.map₂ h₂ (φ := fun x y => x*y) (contDiffAt_fst.mul contDiffAt_snd)

open Layer

theorem deriv (h : Same k f g) (hj : j ≤ k) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have ht := h.match_coeff j hj
  rw [coeff,coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
    (h.left.of_le (by simp)) self_mem_Ici,iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ici _) (h.right.of_le (by simp)) self_mem_Ici] at ht
  exact (smul_right_injective E (inv_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero j) : (j.factorial:ℝ) ≠ 0))) ht

theorem primitive {f g : ℝ → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, Same k (fun e => f e s) (fun e => g e s)) :
    Same k (fun e => Layer.primitive f e t) (fun e => Layer.primitive g e t) := by
  have hd : ContDiffAt ℝ ∞ (fun e => Layer.primitive f e t) 0 := (primitive_cd hf).contDiffAt.comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)
  have he : ContDiffAt ℝ ∞ (fun e => Layer.primitive g e t) 0 := (primitive_cd hg).contDiffAt.comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)
  refine ⟨hd,he,fun j hj => ?_⟩
  rw [coeff,coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
    (hd.of_le (by simp)) self_mem_Ici,iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ici _) (he.of_le (by simp)) self_mem_Ici]
  congr 1
  change variation j (Layer.primitive f) 0 t = variation j (Layer.primitive g) 0 t
  rw [primitive_variation hf,primitive_variation hg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun s hs => (h s hs).deriv hj

end Same

end Taylor
end ReturnLaws
