module

public import Statement
public import Proofs.LateInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Relative separation from the pointwise shooting derivative -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}

def comparison (S : Shot s) (c₁ c₂ : ℝ) :=
  max (2 / lowerWeight S c₁) (Real.exp (2*tailWeight S c₂) * (2*tailWeight S c₂))

def distanceScale (G : Graph s) (S : Shot s) (T e t : ℝ) :=
  Real.exp (-G.I S t/e) * S.width T e t / S.w e

theorem distance_eq (G : Graph s) (S : Shot s) (T e t : ℝ) :
    G.distanceScale S T e t = G.massUnit S T e t := by
  rw [distanceScale,massUnit,peak,div_mul_eq_mul_div]

def Coarse (G : Graph s) (S : Shot s) (T e K : ℝ) :=
  S.Shooting T e ∧ ∀ t ∈ Ico (0:ℝ) T, Comparable K (S.delta T e t) (G.distanceScale S T e t)

theorem delta_exp {Δ : ℝ} (h : 0 < Δ) (hg : Real.log (1+Δ) ≤ a) :
    Real.log (1+Δ) ≤ Δ ∧ Δ ≤ Real.exp a * Real.log (1+Δ) := by
  have hp : 0 < 1+Δ := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hb := (Real.log_le_iff_le_exp hp).mp hg
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hv := mul_le_mul_of_nonneg_left hl hp.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at hv
  exact ⟨by linarith,(show Δ ≤ (1+Δ)*Real.log (1+Δ) by linarith).trans
    (mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by linarith)))⟩

namespace Weights
variable (h : G.Weights S T C c₁ c₂)
include h

theorem comparison_pos : 0 < comparison S c₁ c₂ :=
  lt_max_of_lt_left (div_pos (by norm_num) h.lower_pos)

theorem coarse (hr : G.Relative S T e η) (hη : η ≤ 1/2) :
    G.Coarse S T e (comparison S c₁ c₂) := by
  refine ⟨hr.shooting,?_⟩
  intro t ht
  have hi := Ico_subset_Icc_self ht
  have he := hr.shooting.pos
  have hp := h.A_pos he ht
  have hd := hr.shooting.delta_pos ht
  have hb := abs_le.mp (hr.error _ hi)
  have hh := mul_le_mul_of_nonneg_right hη hp.le
  have hl : G.A S T e t ≤ 2 * Real.log (1 + S.delta T e t) := by
    rw [hr.shooting.log_eq hi]; linarith
  have hu : Real.log (1+S.delta T e t) ≤ 2 * G.A S T e t := by
    rw [hr.shooting.log_eq hi]; linarith
  have hv := delta_exp hd (hu.trans (mul_le_mul_of_nonneg_left (h.A_bound he hi)
    (by norm_num : (0:ℝ) ≤ 2)))
  have hm : 0 < G.massUnit S T e t :=
    mul_pos (peak_pos G S he _) (Shot.width_pos he ht)
  rw [distance_eq]
  refine ⟨hm,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_max_left (2 / lowerWeight S c₁) _) hd.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ h.lower_pos,mul_comm]
    exact (h.tail_lower he ht).trans (hl.trans (mul_le_mul_of_nonneg_left hv.1 (by norm_num)))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le)
  rw [mul_assoc (Real.exp _),mul_assoc]
  exact hv.2.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left (h.tail_upper he hi) (by norm_num))) (Real.exp_pos _).le)

theorem relative_log (hr : G.Relative S T e η) (ht : t ∈ Ico (0:ℝ) T) :
    |Real.log (1+S.delta T e t) / G.A S T e t - 1| ≤ η := by
  have ha := h.A_pos hr.shooting.pos ht
  have hi := Ico_subset_Icc_self ht
  rw [hr.shooting.log_eq hi,div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact hr.error _ hi

theorem separation (hK : comparison S c₁ c₂ ≤ K) (htol : 0 < tol) :
    ∃ σ > 0, ∀ e, S.Shooting T e →
      (∀ t ∈ Icc (0:ℝ) T, G.Variation S e t tol ∧
        |G.scaledSlope S T e t - G.B S t| ≤ σ) →
      G.Separation S T e K tol ∧ G.Inversion S T e tol := by
  let Z := lowerWeight S c₁ * min 1 tol
  have hZ : 0 < Z := mul_pos h.lower_pos (lt_min zero_lt_one htol)
  let η := min (min (1/2) tol) (Z/tailWeight S c₂/2)
  have hp : 0 < η := lt_min (lt_min (by norm_num) htol) (half_pos (div_pos hZ h.tail_pos))
  have hη : η ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hl : η ≤ tol := (min_le_left _ _).trans (min_le_right _ _)
  have hu : η * tailWeight S c₂ < Z :=
    (lt_div_iff₀ h.tail_pos).mp ((min_le_right _ _).trans_lt
      (half_lt_self (div_pos hZ h.tail_pos)))
  refine ⟨min tol (η*c₁),lt_min htol (mul_pos hp h.pos),?_⟩
  intro e hs hv
  have hr : G.Relative S T e η := ⟨hs,hp.le,fun _ => h.compare hs hp.le
    (fun _ ht => (hv _ ht).2.trans (min_le_right _ _))⟩
  refine ⟨⟨hs.delta_anti,hs.delta_end,h.continuous hs.pos,h.A_anti hs.pos,
    A_end G S T e,?_,?_⟩,h.inversion hr htol hu⟩
  · intro t ht
    exact ⟨(hv t ht).1,(hv t ht).2.trans (min_le_left _ _)⟩
  intro t ht
  exact ⟨hs.delta_pos ht,h.A_pos hs.pos ht,(h.relative_log hr ht).trans hl,
    ((h.coarse hr hη).2 _ ht).enlarge h.comparison_pos hK⟩

end Weights
end Graph
end ReturnLaws
