module

public import Statement
public import Proofs.ZeroInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Identification of the branch with the unique real parameters -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}

theorem near {P : ℝ × ℝ → Prop} (h : ∀ᶠ y in 𝓝 (0,2), P y) :
    Small fun e => ∀ j ν, Base j e ν → P (e,ν) := by
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [root_regime,(length_small 1).eventually_lt_const hb] with e hr he
  rw [root_scale] at he
  intro j ν h₀
  apply hs
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  dsimp
  rw [sub_zero,abs_of_pos hr.pos,abs_of_nonneg (sub_nonneg.mpr h₀.near.1)]
  exact ⟨hr.le_root.trans_lt he,(h₀.near.2.trans hr.log_root).trans_lt he⟩

structure Window (j : ℤ) (e ν L : ℝ) : Prop where
  base : Base j e ν
  root : RootRegime e
  patch : Patch e ν L
  wide : (4*spanR L+4)*e ≤ 1

theorem window (hL : 0 < L) :
    Small fun e => ∀ j ν, Base j e ν → Window j e ν L := by
  filter_upwards [near (near_bound hL),root_regime,
    ScaleLimit.mul_small (4*spanR L+4) one_pos] with e h r hw
  exact fun j ν h₀ => ⟨h₀,r,⟨hL,h j ν h₀⟩,hw.le⟩

theorem Patch.re_shift (h : Patch e ν L) (hx : embed x ∈ closedBall (0:Parameter) L) :
    ((shift e ν L (embed x)).re:ℂ) = shift e ν L (embed x) := by
  let d := shift e ν L (embed x)
  have hd : (starRingEnd ℂ) d = d := by
    apply (h.maps hx).unique _ (h.chosen hx).1 _ (h.chosen hx).2
    · rw [mem_closedBall,dist_zero_right,norm_conj]; exact h.norm_shift hx
    have hl := log_conj (1+e*d) (arg_lt_pi_iff.mpr (Or.inl (real_part (h.small hx)).le)).ne
    have hf : (starRingEnd ℂ) (update e ν (embed x) d) = (starRingEnd ℂ) d :=
      congrArg (starRingEnd ℂ) (h.chosen hx).2
    simp [update,embed_eq,← hl,map_ofNat] at hf ⊢
    exact hf
  exact Complex.ext rfl (conj_eq_iff_im.mp hd).symm

theorem fixed_algebra (hf : update e ν u d = d) :
    ((ν:ℂ)+e*u.2)^2 - (ν:ℂ)^2*(1+e*d) =
      4*e*d*(1+e*d) + e*(1+e*d)*(log (1+e*d)+2*u.1) := by
  unfold update at hf
  linear_combination 8*e*hf


def price (j : ℤ) (x : ℂ) := 1/(parameters j x).1

def move (e ν L : ℝ) (x : ℂ) := (shift e ν L (embed x)).re

theorem embedded (hx : x ∈ closedBall (0:ℂ) L) : embed x ∈ closedBall (0:Parameter) L := by
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  exact (embed_norm x).trans hx

theorem curve_move (h : Base j e ν) (hp : 0 < 1+e*t)
    (hf : (ν+e*(x.im/2))^2 - ν^2*(1+e*t) =
      4*e*t*(1+e*t) + e*(1+e*t)*(Real.log (1+e*t)+2*x.re)) :
    curve (abscissa j x) (1/e+t) = 2*x.re := by
  have he := h.pos
  have hv := h.square
  unfold logScale at hv
  have heq : 1/e+t = 1/e*(1+e*t) := by field_simp
  have ha : abscissa j x = 1/e*(ν+e*(x.im/2)) := by
    rw [abscissa,← h.phase]; field_simp
  rw [curve,heq,ha,Real.log_mul (one_div_ne_zero he.ne') hp.ne']
  field_simp
  linear_combination 4*hf + 4*(1+e*t)*hv

namespace Window
variable (h : Window j e ν L)
include h

theorem scale : 4*spanR L + 4 ≤ 1/e := (le_div_iff₀ h.base.pos).mpr h.wide

theorem move_le (hx : x ∈ closedBall (0:ℂ) L) : |move e ν L x| ≤ spanR L :=
  (abs_re_le_norm _).trans (h.patch.norm_shift (embedded hx))

theorem positive (hx : x ∈ closedBall (0:ℂ) L) : 0 < 1+e*move e ν L x := by
  have hh := real_part (h.patch.small (embedded hx))
  simpa [move] using hh

theorem branch (hx : x ∈ closedBall (0:ℂ) L) :
    Coord j x (1/(1/e+move e ν L x)) (abscissa j x/(1/e+move e ν L x)) := by
  have hc := h.scale
  have hd := (abs_le.mp (h.move_le hx)).1
  unfold spanR at hd hc
  have hn : ‖x‖ ≤ L := by simpa [mem_closedBall] using hx
  have hp : 0 < 1/e+move e ν L x := by linarith only [h.patch.size,hc,hd]
  refine coord_of_curve hp ?_ (curve_move h.base (h.positive hx) ?_) ?_
  · rw [abscissa,← h.base.phase]
    linarith only [hc,h.patch.size,neg_le_abs x.im,abs_im_le_norm x,hn,
      mul_le_mul_of_nonneg_right h.base.near.1 (one_div_pos.mpr h.base.pos).le]
  · apply ofReal_injective
    push_cast [ofReal_log (h.positive hx).le]
    have hh := fixed_algebra (h.patch.chosen (embedded hx)).2
    rw [← h.patch.re_shift (embedded hx)] at hh
    rw [embed_eq] at hh
    unfold move
    rw [embed_eq]
    push_cast at hh ⊢
    exact hh
  · linarith only [hc,hd,h.patch.size,hn,re_le_norm x]


theorem coord (hx : x ∈ closedBall (0:ℂ) L) :
    Coord j x (parameters j x).1 (parameters j x).2 := by
  rw [(h.branch hx).params]
  exact h.branch hx

theorem price_eq (hx : x ∈ closedBall (0:ℂ) L) :
    price j x = 1/e+move e ν L x := by
  unfold price; rw [(h.branch hx).params]; exact one_div_one_div _

theorem range (hx : x ∈ closedBall (0:ℂ) L) :
    (j:ℝ)/2 ≤ price j x ∧ price j x ≤ 4*(j:ℝ) := by
  rw [h.price_eq hx]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.move_le hx)
  constructor <;> linarith only [h.scale,h.base.lower,h.base.upper,h₁,h₂,h.base.jpos]

theorem ppos (hx : x ∈ closedBall (0:ℂ) L) : 0 < price j x :=
  (half_pos h.base.jpos).trans_le (h.range hx).1

theorem law (hx : x ∈ closedBall (0:ℂ) L) :
    parameters j x = (1/price j x,abscissa j x / price j x) := by
  rw [h.price_eq hx]; exact (h.branch hx).params

omit h in
theorem emb (hx : x ∈ ball (0:ℂ) L) : embed x ∈ ball (0:Parameter) L := by
  rw [mem_ball,dist_zero_right] at hx ⊢; exact (embed_norm x).trans_lt hx

theorem price_local (hx : x ∈ ball (0:ℂ) L) :
    price j =ᶠ[𝓝 x] fun y => 1/e + move e ν L y := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact h.price_eq (ball_subset_closedBall hy)

theorem price_smooth (hx : x ∈ ball (0:ℂ) L) : ContDiffAt ℝ ∞ (price j) x := by
  apply ContDiffAt.congr_of_eventuallyEq _ (h.price_local hx)
  exact contDiffAt_const.add (reCLM.contDiff.contDiffAt.comp x
    (((h.patch.smooth (emb hx)).restrict_scalars ℝ).comp x embed.contDiff.contDiffAt))

theorem smooth (hx : x ∈ ball (0:ℂ) L) : ContDiffAt ℝ ∞ (parameters j) x := by
  have hne := (h.ppos (ball_subset_closedBall hx)).ne'
  have hp := h.price_smooth hx
  have hh : parameters j =ᶠ[𝓝 x] fun y => (1/price j y,abscissa j y / price j y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h.law (ball_subset_closedBall hy)
  apply ContDiffAt.congr_of_eventuallyEq _ hh
  have hi : ContDiffAt ℝ ∞ (fun y : ℂ => y.im) x := imCLM.contDiff.contDiffAt
  unfold abscissa; fun_prop (disch := assumption)

theorem price_bound (hx : ‖x‖ + 1 < L) : ‖fderiv ℝ (price j) x‖ ≤ spanR L := by
  have hx' : x ∈ ball (0:ℂ) L := by rw [mem_ball,dist_zero_right]; linarith
  have hs : Extension.Local embed x ((1:ℕ)*(1:ℝ)) (spanR L) (shift e ν L ∘ embed) := by
    refine ⟨_,EventuallyEq.rfl,fun z hz => ?_⟩
    have hz' : z ∈ ball (0:Parameter) L :=
      closedBall_subset_ball' (by rw [dist_zero_right]; norm_num; linarith [embed_norm x]) hz
    exact ⟨h.patch.smooth hz',h.patch.norm_shift (ball_subset_closedBall hz')⟩
  have hb := Extension.Local.bound 1 embed_le one_pos hs
  rw [norm_iteratedFDeriv_one,one_pow,div_one] at hb
  rw [(h.price_local hx').fderiv_eq,fderiv_const_add]
  change ‖fderiv ℝ (reCLM ∘ (shift e ν L ∘ embed)) x‖ ≤ _
  rw [fderiv_comp _ reCLM.differentiableAt ((hs.smooth (by simp)).differentiableAt (by simp)),
    reCLM.fderiv]
  exact (reCLM.opNorm_comp_le _).trans (by rw [reCLM_norm,one_mul]; exact hb)

end Window
end Atlas
end Oscillator
end ReturnLaws
