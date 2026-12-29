module

public import Statement
public import Proofs.WindowJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiating the exact frame3-frame equation before taking the top block -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

theorem parameter_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → ℝ → E} (hd : ContDiffAt ℝ ∞ (Function.uncurry H) (0,t)) :
    HasDerivAt (fun e => e • deriv (H e) t) (deriv (H 0) t) 0 := by
  have hh := ((cd_spatial_deriv hd).comp (0:ℝ)
    (f := fun e => (e,t)) (by fun_prop)).differentiableAt (by simp)
  simpa only [Function.comp_def,zero_smul,zero_add,one_smul] using!
    (hasDerivAt_id' (0:ℝ)).fun_smul hh.hasDerivAt

theorem compare_products {R H Y : ℝ → Op n} {R₁ H₁ Y₁ : Op n}
    (hr : HasDerivAt R R₁ 0) (hh : HasDerivAt H H₁ 0) (hy : HasDerivAt Y Y₁ 0)
    (he : ∀ᶠ e in 𝓝 0, A * R e = Y e + R e * H e) :
    A * R₁ = Y₁ + (R₁ * H 0 + R 0 * H₁) :=
  (hr.const_mul A).unique ((hy.fun_add (hr.fun_mul hh)).congr_of_eventuallyEq he)

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem exact_identity (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ e in 𝓝 0, f t * W.frame3 f e t =
      e • deriv (W.frame3 f e) t + W.frame3 f e t * W.raw f e t := by
  have hd := (h.move_jet ht).continuousAt
  have hi : (W.frame3 f 0 t).IsInvertible := by
    rw [moving_zero]; exact inversePair_iff.mp (h.limit ht).split.2.1
  filter_upwards [hd.eventually hi.eventually_nhds] with e he
  have hu := (inversePair_iff.mpr he).1
  rw [raw,Reduction.full,moved]
  unfold frame3 at *
  rw [← mul_assoc,hu,one_mul,add_sub_cancel]

theorem exact_jet (ht : t ∈ Icc W.a W.b) :
    f t * W.moveJet f t = deriv (W.basis f) t +
      (W.moveJet f t * W.raw f 0 t + W.basis f t * W.matrixJet f t) := by
  have hh := h.move_jet ht
  have hf : HasDerivAt (fun e => W.raw f e t) (W.matrixJet f t) 0 :=
    ((h.exact_cd ht).differentiableAt (by simp)).hasDerivAt
  have he := compare_products (A := f t) hh hf
    (parameter_product (h.moving_cd ht)) (h.exact_identity ht)
  rw [moving_zero] at he
  exact he

theorem moving_equation (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    f t (W.moveJet f t (insertAt n 2 0 v)) = deriv (W.basis f) t (insertAt n 2 0 v) +
      (W.moveJet f t (insertAt n 2 0 (W.M f 0 t v)) +
      W.basis f t (insertAt n 2 0 (groupBlock 2 (W.matrixJet f t) v))) := by
  rw [← mul_apply_eq_comp,h.exact_jet ht,add_apply,add_apply,mul_apply_eq_comp,
    mul_apply_eq_comp,exact_zero,insert_top h.rank (h.limit ht).split.2.2.1,
    insert_top h.rank (h.jet_split ht),M_zero]

end Family

end Window
end ReturnLaws
