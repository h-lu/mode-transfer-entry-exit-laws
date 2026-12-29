module

public import Statement
public import Proofs.Stable

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Stable transport at variable speed with a fixed estimate parameter -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B H : ℝ → Op n} {A M : Op n} {x y z v : Vec n}
variable {a b s t r d e C K F G ξ : ℝ} {f : ℝ → Vec n} {U : ℝ → ℝ}

def FastForced (B : ℝ → Op n) (a b e K d : ℝ) (f : ℝ → Vec n) (U : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, ∃ r, 0 < r ∧ r ≤ e ∧ ∃ y,
    HasDerivWithinAt f ((d/r) • B t (f t) + y) (Icc a b) t ∧ ‖y‖ ≤ K*‖f t‖ + U t

theorem Ready.fast_slope (h : Ready B a b e K) (ht : t ∈ Icc a b)
    (hd : |d| = 1) (hr : 0 < r) (hre : r ≤ e) (hy : ‖y‖ ≤ K*‖f t‖ + F)
    (hx : HasDerivWithinAt f ((d/r) • B t (f t) + y) (Icc a b) t) :
    ∃ p, HasDerivWithinAt (fun x => energy (metric B x) (f x)) p (Icc a b) t ∧
      e*d*p ≤ -(4*decay K)*energy (metric B t) (f t) + 2*decay K*(4*K^2*e*F)^2 := by
  have he := h.2.1
  have hk := h.1.pos
  have hh : r*(K+2*K*K) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hre (by positivity)).trans h.2.2
  obtain ⟨p,hp,hu⟩ := energy_slope h.1 ht hr hd hh hy hx
  refine ⟨p,hp,?_⟩
  have hn : 0 ≤ energy (metric B t) (f t) := nonnegative (h.1.stable _ ht) _
  have hδ := decay_pos hk
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hu he.le,
    mul_le_mul_of_nonneg_right hre (show 0 ≤ 4*decay K*energy (metric B t) (f t) by positivity),
    mul_le_mul_of_nonneg_right hre (show 0 ≤ 2*decay K*e*r*(4*K^2*F)^2 by positivity)]

theorem Ready.fast_estimate (h : Ready B a b e K) (hd : |d| = 1) (hf : FastForced B a b e K d f U)
    (hu : Envelope a b e K d U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : 0 ≤ d*(t-s)) :
    ‖f t‖ ≤ K*‖f s‖*fade K e d s t + gain K*e*U t := by
  let W := fun x => energy (metric B x) (f x) - (4*K^2*e*U x)^2
  have he := h.2.1
  have hK := h.1.pos
  have hh : W t ≤ W s * Real.exp (-(4*decay K)*(d*(t-s))/e) := by
    apply oriented_exp hd he _ hs ht hst
    intro x hx
    obtain ⟨r,hr,hre,y,hy,hb⟩ := hf x hx
    obtain ⟨p,hp,hr⟩ := h.fast_slope hx hd hr hre hb hy
    obtain ⟨hu',q,hq,hq'⟩ := hu x hx
    refine ⟨_,hp.fun_sub ((hq.const_mul (4*K^2*e)).pow 2),?_⟩
    simp only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,W]
    linarith only [hr,mul_le_mul_of_nonneg_left hq'
      (show 0 ≤ 2*(4*K^2*e)^2*U x by positivity)]
  have hh' : W t ≤ K*‖f s‖^2 * (fade K e d s t)^2 := by
    have h₁ : W s ≤ K*‖f s‖^2 := by
      apply (sub_le_self _ (sq_nonneg _)).trans
      exact (energy_le _ _).trans (mul_le_mul_of_nonneg_right (h.1.bound _ hs) (sq_nonneg _))
    rw [fade,sq (Real.exp _),← Real.exp_add,
      show -(2*decay K)*(d*(t-s))/e+ -(2*decay K)*(d*(t-s))/e =
        -(4*decay K)*(d*(t-s))/e by ring]
    exact hh.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have hp := (hu t ht).1
  have hg := gain_pos hK
  have hr := fade_pos K e d s t
  apply le_of_sq_le_sq _ (by positivity)
  have ha : K*(4*K^2*e*U t)^2 ≤ (gain K*e*U t)^2 := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right h.1.large (show 0 ≤ K*(4*K^2*e*U t)^2 by positivity)]
  have hb : 0 ≤ (K*‖f s‖*fade K e d s t)*(gain K*e*U t) := by positivity
  unfold W at hh'
  linarith only [h.1.lower _ ht (f t),mul_le_mul_of_nonneg_left hh' hK.le,ha,hb]



theorem Envelope.reciprocal (he : 0 < e) (hs : e ≤ decay K)
    (ht : ∀ t ∈ Icc a b, 1 ≤ |t|) (hF : 0 ≤ F) :
    Envelope a b e K 1 (fun t => F / |t|) := by
  intro t h
  have hp := zero_lt_one.trans_le (ht t h)
  obtain ⟨p,hp',hd⟩ : ∃ p : ℝ, p ≤ 1 ∧ HasDerivAt (fun t : ℝ => |t|) p t := by
    rcases lt_or_gt_of_ne (abs_pos.mp hp) with hl|hr
    · refine ⟨-1,by norm_num, (hasDerivAt_id' t).neg.congr_of_eventuallyEq ?_⟩
      filter_upwards [gt_mem_nhds hl] with x hx using abs_of_neg hx
    refine ⟨1,le_rfl,(hasDerivAt_id' t).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hr] with x hx using abs_of_pos hx
  have ha := (hasDerivAt_const t F).div hd hp.ne'
  refine ⟨by positivity,_,ha.hasDerivWithinAt,?_⟩
  have hq : e*p ≤ decay K*|t| :=
    (mul_le_of_le_one_right he.le hp').trans (hs.trans (le_mul_of_one_le_right
      (he.le.trans hs) (ht t h)))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hq hF]

def trail (K e a t : ℝ) := Real.exp (-decay K*(t-a)/e)

theorem trail_pos (K e a t : ℝ) : 0 < trail K e a t := Real.exp_pos _

theorem trail_deriv (K e a t : ℝ) :
    HasDerivAt (trail K e a) (trail K e a t * (-decay K/e)) t := by
  unfold trail
  simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const a).const_mul (-decay K)).div_const e).exp

theorem Envelope.trail_mul (he : 0 < e) (hF : 0 ≤ F) :
    Envelope a b e K 1 (fun t => F * trail K e a t) := by
  intro t _
  refine ⟨mul_nonneg hF (trail_pos ..).le,_,((trail_deriv K e a t).const_mul F).hasDerivWithinAt,?_⟩
  field_simp
  exact le_of_eq (by ring)

theorem fade_trail (hk : 0 < K) (he : 0 < e) (hat : a ≤ t) :
    fade K e 1 a t ≤ trail K e a t := by
  apply Real.exp_le_exp.mpr
  rw [one_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [decay_pos hk]) (sub_nonneg.mpr hat)) he.le

end Lyapunov
end ReturnLaws
