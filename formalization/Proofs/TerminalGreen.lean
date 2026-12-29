module

public import Statement
public import Proofs.SecondaryFamily
public import Proofs.MiddleScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The forward kernel estimate and the backward scalar comparison -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

variable {A : ℝ → Op n} {f : ℝ → Vec n} {g p h : ℝ → ℝ}

theorem Driven.past (h : Driven A e a b Y f) (hab : a ≤ b) (he : 0 < e)
    (hη : 0 < η) (hC : 0 ≤ C)
    (hs : ∀ t ∈ Icc a b, p b - p t = ∫ x in t..b, g x)
    (hu : ∀ t ∈ Icc a b, ‖normEvol A g e b t (weighted e p f t)‖ ≤
      C*Real.exp (-η*((b-t)/e))) :
    ‖weighted e p Y b - normEvol A g e b a (weighted e p Y a)‖ ≤ C/η := by
  let G := fun t => normEvol A g e b t (weighted e p f t)
  let z := (b-a)/e
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab) he.le
  have hh := Layer.affine (fun t => G (b-t)) 0 he z
  rw [show 0+e*z=b-a by unfold z; rw [zero_add,mul_div_cancel₀ _ he.ne'],
    intervalIntegral.integral_comp_sub_left G b,sub_sub_cancel,sub_zero] at hh
  rw [h.normalized hab hs,one_div,← hh,intervalIntegral.integral_of_le hz]
  have hw (s) (hs : s ∈ Ioc 0 z) : ‖G (b-(0+e*s))‖ ≤ C * Real.exp (-η*s) := by
    have hb := (le_div_iff₀ he).mp hs.2
    have hl : b-(0+e*s) ∈ Icc a b := by
      constructor <;> linarith only [hb,mul_pos he hs.1]
    have ht := hu _ hl
    rw [zero_add]
    rwa [sub_sub_cancel,zero_add,mul_div_cancel_left₀ _ he.ne'] at ht
  have hsub : Ioc 0 z ⊆ Ici (0:ℝ) := fun _ hh => hh.1.le
  have hi := Layer.exp_integrable hη 0 C
  apply (norm_integral_le_of_norm_le (hi.mono_set hsub)
    ((ae_restrict_mem measurableSet_Ioc).mono hw)).trans
  apply le_trans (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_pos _).le)
    (Eventually.of_forall fun _ => @hsub _))
  rw [Layer.exp_integral hη,mul_zero,Real.exp_zero,mul_one]

theorem scalar_backward (hab : a ≤ b) (he : 0 < e) (hγ : 0 < γ)
    (hg : ContinuousOn g (Icc a b)) (hs : ∀ x ∈ Icc a b, γ ≤ g x)
    (hp : ∀ x ∈ Icc a b, ∃ f : ℝ,
      HasDerivWithinAt p ((g x*p x + f)/e) (Icc a b) x ∧ -C ≤ f)
    (hc : 0 ≤ C) (hu : 0 ≤ U) (hb : p b ≤ U) :
    p a ≤ U + C/γ := by
  let z := U + C/γ
  have hz : 0 ≤ z := by unfold z; positivity
  let d := fun x => -(∫ t in a..x, g t)/e
  have hd : MonotoneOn (fun x => Real.exp (d x) * (p x - z)) (Icc a b) := by
    apply mono_of_slope
    intro x hx
    obtain ⟨f,hf,hb'⟩ := hp _ hx
    have ht : HasDerivWithinAt d (-g x/e) (Icc a b) x :=
      (Volterra.primitive hg (left_mem_Icc.mpr hab) hx).neg.div_const e
    refine ⟨_,ht.exp.fun_mul (hf.sub_const z),?_⟩
    have h₁ : C ≤ γ*z := by
      unfold z
      rw [mul_add,mul_div_cancel₀ _ hγ.ne']
      exact le_add_of_nonneg_left (mul_nonneg hγ.le hu)
    have h₂ : 0 ≤ f + g x*z := by
      linarith only [h₁,hb',mul_le_mul_of_nonneg_right (hs _ hx) hz]
    apply le_trans (div_nonneg (mul_nonneg (Real.exp_pos (d x)).le h₂) he.le)
    exact le_of_eq (by ring)
  have hh := hd (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h₀ : p b - z ≤ 0 := sub_nonpos.mpr (hb.trans
    (le_add_of_nonneg_right (div_nonneg hc hγ.le)))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h₀)) (Real.exp_pos _))

end Passage
end ReturnLaws
