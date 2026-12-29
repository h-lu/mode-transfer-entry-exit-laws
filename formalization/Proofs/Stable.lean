module

public import Statement
public import Proofs.LyapunovEnergy
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Stable comparison with a variable envelope -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B H : ℝ → Op n} {A M : Op n} {x y z v : Vec n}
variable {a b s t r d e C K F G ξ : ℝ} {f : ℝ → Vec n} {U : ℝ → ℝ}

theorem oriented_anti {g : ℝ → ℝ} (hd : |d| = 1)
    (hg : ∀ t ∈ Icc a b, ∃ p, HasDerivWithinAt g p (Icc a b) t ∧ d*p ≤ 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : 0 ≤ d*(t-s)) : g t ≤ g s := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with rfl|rfl
  · simp only [one_mul,sub_nonneg] at hst hg
    exact anti_of_slope hg hs ht hst
  · simp only [neg_one_mul,neg_nonpos,neg_nonneg,sub_nonpos] at hst hg
    exact mono_of_slope hg ht hs hst

theorem oriented_exp {g : ℝ → ℝ} (hd : |d| = 1) (he : 0 < e)
    (hg : ∀ t ∈ Icc a b, ∃ p, HasDerivWithinAt g p (Icc a b) t ∧ e*d*p ≤ -ξ*g t)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : 0 ≤ d*(t-s)) :
    g t ≤ g s * Real.exp (-ξ*(d*(t-s))/e) := by
  let F := fun x => g x * Real.exp (ξ*d/e*x)
  have hh : F t ≤ F s := by
    apply oriented_anti hd _ hs ht hst
    intro x hx
    obtain ⟨p,hp,hb⟩ := hg x hx
    refine ⟨_,hp.fun_mul ((hasDerivAt_id' x).const_mul (ξ*d/e)).exp.hasDerivWithinAt,?_⟩
    have h₁ : d*(ξ*d/e) = ξ/e := by
      rw [← mul_div_assoc,mul_left_comm,← sq,← sq_abs,hd,one_pow,mul_one]
    have h₂ : d*p + d*(ξ*d/e)*g x ≤ 0 := by
      rw [h₁,div_mul_eq_mul_div,← le_neg_iff_add_nonpos_left,div_le_iff₀ he]
      linarith only [hb]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h₂ (Real.exp_pos (ξ*d/e*x)).le]
  rw [show -ξ*(d*(t-s))/e = ξ*d/e*s-ξ*d/e*t by ring,Real.exp_sub,← mul_div_assoc,
    le_div_iff₀ (Real.exp_pos _)]
  exact hh

def Envelope (a b e K d : ℝ) (U : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, 0 ≤ U t ∧ ∃ p, HasDerivWithinAt U p (Icc a b) t ∧
    -decay K*U t ≤ e*d*p

def Forced (B : ℝ → Op n) (a b e K d : ℝ) (f : ℝ → Vec n) (U : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, ∃ y, HasDerivWithinAt f ((d/e) • B t (f t) + y) (Icc a b) t ∧
    ‖y‖ ≤ K*‖f t‖ + U t

def Ready (B : ℝ → Op n) (a b e K : ℝ) :=
  Control B a b K ∧ 0 < e ∧ e*(K+2*K*K) ≤ 1/4

theorem Control.ready (h : Control B a b K) : Small fun e => Ready B a b e K := by
  filter_upwards [ScaleLimit.pos,ScaleLimit.mul_small (K+2*K*K)
    (by norm_num : (0:ℝ) < 1/4)] with e he hh
  exact ⟨h,he,by rw [mul_comm]; exact hh.le⟩

def fade (K e d s t : ℝ) := Real.exp (-(2*decay K)*(d*(t-s))/e)

theorem fade_pos (K e d s t : ℝ) : 0 < fade K e d s t := Real.exp_pos _

theorem Ready.estimate (h : Ready B a b e K) (hd : |d| = 1) (hf : Forced B a b e K d f U)
    (hu : Envelope a b e K d U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : 0 ≤ d*(t-s)) :
    ‖f t‖ ≤ K*‖f s‖*fade K e d s t + gain K*e*U t := by
  let W := fun x => energy (metric B x) (f x) - (4*K^2*e*U x)^2
  have he := h.2.1
  have hK := h.1.pos
  have hh : W t ≤ W s * Real.exp (-(4*decay K)*(d*(t-s))/e) := by
    apply oriented_exp hd he _ hs ht hst
    intro x hx
    obtain ⟨y,hy,hb⟩ := hf x hx
    obtain ⟨p,hp,hr⟩ := energy_slope h.1 hx he hd h.2.2 hb hy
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

theorem Envelope.const (hK : 0 < K) (hF : 0 ≤ F) : Envelope a b e K d (fun _ => F) := by
  intro x _
  exact ⟨hF,0,hasDerivWithinAt_const _ _ _,by
    rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos hK).le) hF⟩

theorem Ready.sub {a' b' : ℝ} (h : Ready B a b e K) (hs : Icc a' b' ⊆ Icc a b) :
    Ready B a' b' e K := ⟨h.1.sub hs,h.2⟩

theorem Forced.sub {a' b' : ℝ} (h : Forced B a b e K d f U) (hs : Icc a' b' ⊆ Icc a b) :
    Forced B a' b' e K d f U := by
  intro x hx
  obtain ⟨y,hd,hb⟩ := h x (hs hx)
  exact ⟨y,hd.mono hs,hb⟩

theorem fade_le (hk : 0 < K) (he : 0 < e) (hs : 0 ≤ d*(t-s)) : fade K e d s t ≤ 1 := by
  have hp := decay_pos hk
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs) he.le)

end Lyapunov
end ReturnLaws
