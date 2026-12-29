module

public import Statement
public import Proofs.LateDrop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Relative accuracy of the clipped inverse -/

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

structure Relative (G : Graph s) (S : Shot s) (T e η : ℝ) : Prop where
  shooting : S.Shooting T e
  nonneg : 0 ≤ η
  error : ∀ t ∈ Icc (0:ℝ) T, |S.logDrop T e t - G.A S T e t| ≤ η*G.A S T e t

namespace Weights
variable (h : G.Weights S T C c₁ c₂)
include h

theorem accuracy (he : 0 < e) (ht : t ∈ Ico (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (hη : 0 ≤ η) (htol : 0 < tol) (hsmall : η * tailWeight S c₂ < lowerWeight S c₁ * min 1 tol)
    (hd : |G.A S T e u - G.A S T e t| ≤ η*G.A S T e t) :
    |u-t| ≤ tol*S.width T e t := by
  have hi := Ico_subset_Icc_self ht
  have hm := Shot.width_pos (S := S) he ht
  have hv := peak_pos G S he t
  have hx := mul_pos hv hm
  have hK := mul_pos h.lower_pos hv
  have hs : |G.A S T e u - G.A S T e t| <
      lowerWeight S c₁ * G.peak S e t * (min 1 tol*S.width T e t) := by
    apply (hd.trans (mul_le_mul_of_nonneg_left (h.tail_upper he hi) hη)).trans_lt
    rw [← mul_assoc]
    refine (mul_lt_mul_of_pos_right hsmall hx).trans_eq ?_
    ring
  rcases le_total u t with hl|hl
  · have hh := h.gap_lower he hi hu hi hl (le_add_of_nonneg_right (naturalWidth_pos he ht.1).le)
    rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    apply le_of_mul_le_mul_left _ hK
    exact (hh.trans ((le_abs_self _).trans hs.le)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le) hK.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  by_contra! he'
  let b := t + min 1 tol*S.width T e t
  have hlt : t ≤ b := le_add_of_nonneg_right
    (mul_nonneg (le_min zero_le_one htol.le) hm.le)
  have hlu : b ≤ u := by
    unfold b
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) tol) hm.le]
  have hb : b ∈ Icc 0 T := ⟨ht.1.trans hlt,hlu.trans hu.2⟩
  have hr : b ≤ t + S.naturalWidth e t :=
    add_le_add le_rfl ((mul_le_of_le_one_left hm.le (min_le_left _ _)).trans (S.width_le _ _ _))
  have hh := h.gap_lower he hi hi hb hlt hr
  rw [show b - t = min 1 tol * S.width T e t from add_sub_cancel_left _ _] at hh
  have hm' := (h.A_anti he).antitoneOn hb hu hlu
  have := (abs_lt.mp hs).1
  linarith

theorem estimate_root (he : 0 < e) (hv : 0 ≤ Real.log (d/S.target e T)) :
    let v := Real.log (d/S.target e T)
    let a := G.A S T e
    let u := G.estimate S T e d
    u ∈ Icc 0 T ∧ (v ≤ a 0 → a u = v ∧ ∀ z ∈ Icc (0:ℝ) T, a z = v → z = u) ∧
      (a 0 < v → u = 0) := by
  let v := Real.log (d/S.target e T)
  dsimp only
  by_cases hh : v ≤ G.A S T e 0
  · have hi : v ∈ Icc (G.A S T e T) (G.A S T e 0) := ⟨(A_end G S T e).trans_le hv,hh⟩
    have hu : ∃ u, u ∈ Icc 0 T ∧ G.A S T e u = v :=
      intermediate_value_Icc' h.length.le (h.A_cont he) hi
    have hc : G.estimate S T e d ∈ Icc 0 T ∧ G.A S T e (G.estimate S T e d) = v := by
      rw [estimate,ite_eq_left hh]
      exact Classical.epsilon_spec hu
    exact ⟨hc.1,fun _ => ⟨hc.2,fun z hz he' =>
      (h.A_anti he).injOn hz hc.1 (he'.trans hc.2.symm)⟩,fun ha => False.elim (hh.not_gt ha)⟩
  have h₀ : G.estimate S T e d = 0 := by rw [estimate,ite_eq_right hh]
  exact ⟨h₀.symm ▸ left_mem_Icc.mpr h.length.le,fun h => False.elim (hh h),fun _ => h₀⟩

theorem inversion (hr : G.Relative S T e η) (htol : 0 < tol)
    (hsmall : η * tailWeight S c₂ < lowerWeight S c₁ * min 1 tol) :
    G.Inversion S T e tol := by
  intro d hd
  have hs := hr.shooting
  have he := hs.pos
  have hv := Real.log_nonneg ((one_le_div hs.final_pos).mpr hd.1)
  obtain ⟨hu,ha,hb⟩ := h.estimate_root he hv
  obtain ⟨t,ht,heq⟩ := hs.covers hd
  let u := G.estimate S T e d
  have hh : Real.log (d/S.target e T) = S.logDrop T e t := by
    rw [← heq,Real.log_div (hs.target_pos ht).ne' hs.final_pos.ne',logDrop]
  refine ⟨hu,ha,hb,t,ht,heq ▸ hs.hit ht,?_,?_⟩
  · intro hd'
    have hl : t < T := lt_of_le_of_ne ht.2 (by rintro rfl; exact hd'.ne heq)
    refine ⟨hl,h.accuracy he ⟨ht.1,hl⟩ hu hr.nonneg htol hsmall ?_⟩
    rcases le_or_gt (Real.log (d/S.target e T)) (G.A S T e 0) with hx|hx
    · rw [(ha hx).1,hh]
      exact hr.error _ ht
    rw [hb hx,abs_of_nonneg (sub_nonneg.mpr ((h.A_anti he).antitoneOn
      (left_mem_Icc.mpr h.length.le) ht ht.1))]
    exact (sub_le_sub_right (hx.le.trans_eq hh) _).trans
      ((le_abs_self _).trans (hr.error _ ht))
  intro hd'
  have ht' : t = T := hs.anti.injOn ht (right_mem_Icc.mpr h.length.le) (heq.trans hd')
  refine ⟨?_,ht'⟩
  have hlog : Real.log (d/S.target e T) = 0 := by
    rw [hd',div_self hs.final_pos.ne',Real.log_one]
  have hp := h.A_pos he (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,h.length⟩)
  exact ((ha (hlog.trans_le hp.le)).2 T (right_mem_Icc.mpr h.length.le)
    ((A_end G S T e).trans hlog.symm)).symm

end Weights
end Graph
end ReturnLaws
