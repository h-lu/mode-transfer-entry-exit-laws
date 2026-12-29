module

public import Statement
public import Proofs.SmoothJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Common real invariant spaces of the constructed family

The coupling agrees exactly at two sections one period apart. Their difference
recovers the projection onto the second plane. -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
open Metric
variable {T : ℂ → ℂ}

theorem period (he : 0 < e) (q : ℂ) :
    (model (1/e) q).C (((2*Real.pi*e-1:ℝ):ℂ)+1) = 1+q := by
  have hn := ofReal_ne_zero.mpr he.ne'
  have heq : -I*(1/(e:ℂ))*(((2*Real.pi*e-1:ℝ):ℂ)+1).re = -(2*Real.pi*I) := by
    simp only [add_re,ofReal_re,one_re,sub_add_cancel,ofReal_mul,ofReal_ofNat]
    field_simp
  simp only [model,heq,exp_neg,exp_two_pi_mul_I,inv_one,mul_one]

theorem difference (he : 0 < e) (q : ℂ) (y : Planes) :
    let A := (model (1/e) q).field e 1
    A (2*Real.pi*e-1) y - A (-1) y = (2*Real.pi*e) • pair 0 (y 1) := by
  have hh : (model (1/e) q).C (((-1:ℝ):ℂ)+1) = 1+q := by simp [model]
  dsimp only [field]
  rw [period he,hh]
  apply planes_ext
  · simp [model]
  · simp [real_smul]
    ring

variable {V : Submodule ℝ Planes}

theorem whole_plane {v : ℂ} (hv : v ≠ 0) (h₀ : pair 0 v ∈ V) (h₁ : pair 0 (I*v) ∈ V)
    (z : ℂ) : pair 0 z ∈ V := by
  have hh := V.add_mem (V.smul_mem (z/v).re h₀) (V.smul_mem (z/v).im h₁)
  have heq : (z/v).re • pair 0 v + (z/v).im • pair 0 (I*v) = pair 0 z := by
    apply planes_ext
    · simp
    · simp only [PiLp.add_apply,PiLp.smul_apply,pair_snd,real_smul]
      rw [← mul_assoc,← add_mul,re_add_im,div_mul_cancel₀ _ hv]
  rwa [heq] at hh

theorem invariant_top (he : 0 < e) (he' : 2*Real.pi*e ≤ 5) (hq : ‖q‖ < 1)
    (hne : V ≠ ⊥)
    (h : ∀ x ∈ Icc (-3:ℝ) 4, ∀ y ∈ V, (model (1/e) q).field e 1 x y ∈ V) : V = ⊤ := by
  have h₀ := h (-1) (by constructor <;> norm_num)
  have hn := ofReal_ne_zero.mpr he.ne'
  have proj (y) (hy : y ∈ V) : pair 0 (y 1) ∈ V := by
    have hpos : 0 < 2*Real.pi*e := by positivity
    have hi := V.sub_mem (h (2*Real.pi*e-1) ⟨by linarith,by linarith⟩ y hy) (h₀ y hy)
    rw [difference he] at hi
    simpa only [inv_smul_smul₀ hpos.ne'] using V.smul_mem (2*Real.pi*e)⁻¹ hi
  have hz : 1+q ≠ 0 := fun heq => by
    rw [show q = -1 by linear_combination heq] at hq
    simp at hq
  have hm (y : Planes) :
      (model (1/e) q).field e 1 (-1) y 1 = e*(1+q)*y 0 + (-1+I)*y 1 := by
    simp [field,model]
  have hex : ∃ v : ℂ, v ≠ 0 ∧ pair 0 v ∈ V := by
    obtain ⟨y,hy,hy'⟩ := (Submodule.ne_bot_iff V).mp hne
    by_cases h₁ : y 1 = 0
    · have h₂ : y 0 ≠ 0 := fun h₂ => hy' (planes_ext h₂ h₁)
      refine ⟨_,?_,proj _ (h₀ y hy)⟩
      rw [hm,h₁,mul_zero,add_zero]
      exact mul_ne_zero (mul_ne_zero hn hz) h₂
    exact ⟨_,h₁,proj _ hy⟩
  obtain ⟨v,hv,hi⟩ := hex
  have hj : pair 0 (I*v) ∈ V := by
    have hu := V.add_mem (proj _ (h₀ _ hi)) hi
    rw [hm,pair_fst,pair_snd,mul_zero,zero_add] at hu
    convert hu using 1
    apply planes_ext
    · simp
    · simp; ring
  have all₂ := whole_plane hv hi hj
  apply Submodule.eq_top_iff'.mpr
  intro y
  let v' := y 0 / e
  let z := (model (1/e) q).field e 1 (-1) (pair 0 v')
  have h₁ : z ∈ V := h₀ _ (all₂ v')
  have hz' : y = z + pair 0 (y 1 - z 1) := by
    apply planes_ext
    · simp [z,field,model,v',mul_div_cancel₀ _ hn]
    · simp
  exact hz'.symm ▸ V.add_mem h₁ (all₂ (y 1-z 1))

theorem irreducible (he : 0 < e) (he' : 2*Real.pi*e ≤ 5) (hq : ‖q‖ < 1) :
    Irreducible ((model (1/e) q).field e 1) := by
  intro V hv
  exact or_iff_not_imp_left.mpr (fun hne => invariant_top he he' hq hne hv)

end Oscillator.Prescribe
end ReturnLaws
