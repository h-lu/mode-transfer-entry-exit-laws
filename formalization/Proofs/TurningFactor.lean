module

public import Statement
public import Proofs.TurningSmooth
public import Proofs.DuoTurns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Factoring out both moving turns with a positive smooth quotient -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

structure Profile (Q : E → ℝ → ℝ) (p : E) (a b : ℝ) where
  L : E → ℝ
  R : E → ℝ
  turns : Turns (Q p) a (L p) (R p) b
  smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry Q) (p,t)
  left : ContDiffAt ℝ ∞ L p
  right : ContDiffAt ℝ ∞ R p
  zeros : ∀ᶠ e in 𝓝 p, Q e (L e) = 0 ∧ Q e (R e) = 0

theorem profile [CompleteSpace E] (ht : Turns (Q p) a l r b)
    (hs : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry Q) (p,t)) :
    Nonempty (Profile Q p a b) := by
  obtain ⟨ha,hg,hb,hl,hr,hL,hR,h₁,h₂⟩ := ht
  obtain ⟨L,he,hd,hZ⟩ := branch (hs l ⟨ha.le,(hg.trans hb).le⟩) hl hL
  obtain ⟨R,hf,hc,hY⟩ := branch (hs r ⟨(ha.trans hg).le,hb.le⟩) hr hR
  exact ⟨⟨L,R,by rw [he,hf]; exact ⟨ha,hg,hb,hl,hr,hL,hR,h₁,h₂⟩,hs,hd,hc,hZ.and hY⟩⟩

namespace Profile
variable (h : Profile Q p a b)

def factor := divide (divide Q h.L) h.R

theorem low : a < h.L p := h.turns.1
theorem gap : h.L p < h.R p := h.turns.2.1
theorem high : h.R p < b := h.turns.2.2.1
include h in
theorem span : a < b := h.low.trans (h.gap.trans h.high)
theorem mem_l : h.L p ∈ Icc a b := ⟨h.low.le,(h.gap.trans h.high).le⟩
theorem mem_r : h.R p ∈ Icc a b := ⟨(h.low.trans h.gap).le,h.high.le⟩

theorem cd (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ (Function.uncurry h.factor) (p,t) := by
  have hh (u) (hu : u ∈ Icc a b) :=
    divide_cd h.left (h.smooth _ h.mem_l) (h.smooth u hu)
  exact divide_cd h.right (hh _ h.mem_r) (hh t ht)

theorem ordered : ∀ᶠ e in 𝓝 p, a < h.L e ∧ h.L e < h.R e ∧ h.R e < b := by
  exact (h.left.continuousAt.eventually (lt_mem_nhds h.low)).and
    ((h.left.continuousAt.eventually_lt h.right.continuousAt h.gap).and
      (h.right.continuousAt.eventually (gt_mem_nhds h.high)))

theorem equation : ∀ᶠ e in 𝓝 p, ∀ t, Q e t = (t-h.L e)*(t-h.R e)*h.factor e t := by
  filter_upwards [h.ordered,h.zeros] with e ho hz t
  have hu : divide Q h.L e (h.R e) = 0 := by
    rw [quotient ho.2.1.ne',hz.1,hz.2,sub_self,zero_div]
  rw [factor,mul_assoc,restore,hu,sub_zero,restore,hz.1,sub_zero]

theorem diff (ht : t ∈ Icc a b) :
    deriv (Q p) t = ((t-h.R p)+(t-h.L p))*h.factor p t +
        (t-h.L p)*(t-h.R p)*deriv (h.factor p) t := by
  have hd : ContDiffAt ℝ ∞ (h.factor p) t :=
    (h.cd ht).comp t (f := fun y => (p,y)) (by fun_prop)
  have hh := (((hasDerivAt_id' t).sub_const (h.L p)).mul
    ((hasDerivAt_id' t).sub_const (h.R p))).mul (hd.differentiableAt (by simp)).hasDerivAt
  simpa only [one_mul,mul_one,Pi.mul_apply] using
    (hh.congr_of_eventuallyEq (f₁ := Q p) (Eventually.of_forall h.equation.self_of_nhds)).deriv

theorem positive (ht : t ∈ Icc a b) : 0 < h.factor p t := by
  obtain ⟨_,_,_,hl,hr,hL,hR,hn,hp⟩ := h.turns
  have he := h.equation.self_of_nhds t
  rcases lt_trichotomy t (h.L p) with hx|hx|hx
  · have hv := hp t (.inl ⟨ht.1,hx⟩)
    rw [he] at hv
    exact pos_of_mul_pos_right hv (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hx.le) (sub_nonpos.mpr (hx.trans h.gap).le))
  · subst t
    have hv := (Duo.left_sign h.gap hl hL hn).1
    rw [h.diff h.mem_l,sub_self,add_zero,zero_mul,zero_mul,add_zero] at hv
    exact lt_of_not_ge fun hq => hv.not_ge
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.gap.le) hq)
  rcases lt_trichotomy t (h.R p) with hy|hy|hy
  · have hv := hn t ⟨hx,hy⟩
    rw [he] at hv
    exact lt_of_not_ge fun hq => hv.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (sub_nonpos.mpr hy.le)) hq)
  · subst t
    have hv := (Duo.right_sign h.gap hr hR hn).1
    rw [h.diff h.mem_r,sub_self,zero_add,mul_zero,zero_mul,add_zero] at hv
    exact pos_of_mul_pos_right hv (sub_nonneg.mpr h.gap.le)
  have hv := hp t (.inr ⟨hy,ht.2⟩)
  rw [he] at hv
  exact pos_of_mul_pos_right hv (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le))

end Profile

end Turning
end ReturnLaws
