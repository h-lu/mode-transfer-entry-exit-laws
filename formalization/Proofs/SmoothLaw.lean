module

public import Statement
public import Proofs.SmoothHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Flat targets for the whole closed interval of limiting exits -/

namespace Oscillator
open Complex
variable {p : ℂ} {x e : ℝ}

def sqrtP (p : ℂ) := exp (log p/2)

theorem sqrtP_sq (hp : p ≠ 0) : sqrtP p ^ 2 = p := by
  rw [sqrtP,sq,← exp_add,add_halves,exp_log hp]

theorem sqrtP_smooth (hp : 0 < p.re) : ContDiffAt ℂ ∞ sqrtP p :=
  ((Complex.contDiffAt_log (Or.inl hp)).div_const _).cexp

theorem sqrtP_nonneg (p : ℂ) : 0 ≤ (sqrtP p).re := by
  rw [sqrtP,exp_re,div_ofNat_im,log_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [neg_pi_lt_arg p]) (by linarith [arg_le_pi p]))

theorem sqrtP_real (hx : 0 < x) : sqrtP x = Real.sqrt x := by
  rw [sqrtP,← ofReal_log hx.le]
  have heq : Real.exp (Real.log x/2) = Real.sqrt x := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hx,Real.sq_sqrt hx.le]
  rw [← heq,ofReal_exp,ofReal_div,ofReal_ofNat]

theorem sqrtP_norm (hp : p ≠ 0) : ‖sqrtP p‖^2 = ‖p‖ := by rw [← norm_pow,sqrtP_sq hp]

theorem sqrtP_lower (hp : p ≠ 0) : p.re ≤ (sqrtP p).re^2 := by
  have h := congrArg re (sqrtP_sq hp)
  rw [sq,mul_re] at h
  nlinarith

namespace Prescribe
variable {d b : ℝ}

theorem center_bounds (he : 0 < e) (ht : 2*e ≤ 1) (hp : p ∈ disk e) :
    1 ≤ p.re ∧ 1/e/2 ≤ p.re ∧ ‖p‖ ≤ 4*p.re := by
  obtain ⟨z,hz,rfl⟩ := disk_shift hp
  have h₁ : -(1:ℝ) ≤ z.re := by linarith [neg_le_abs z.re,abs_re_le_norm z]
  have h₂ : 2 ≤ 1/e := (le_div_iff₀ he).mpr ht
  rw [add_re,← ofReal_one,← ofReal_div,ofReal_re]
  refine ⟨by linarith,by linarith,(norm_add_le _ _).trans ?_⟩
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  linarith

theorem root_bounds (he : 0 < e) (ht : 2*e ≤ 1) (hp : p ∈ disk e) :
    0 < p.re ∧ 0.5 / Real.sqrt e ≤ (sqrtP p).re ∧ (sqrtP p).re ≤ 2*p.re := by
  obtain ⟨h₁,h₂,h₃⟩ := center_bounds he ht hp
  have hn : p ≠ 0 := by intro h; norm_num [h] at h₁
  refine ⟨by linarith,le_of_sq_le_sq ?_ (sqrtP_nonneg _),?_⟩
  · rw [div_pow,Real.sq_sqrt he.le]
    apply le_trans _ (sqrtP_lower hn)
    exact le_trans (by field_simp; norm_num) h₂
  apply (re_le_norm _).trans
  apply le_of_sq_le_sq _ (by linarith)
  rw [sqrtP_norm hn]
  nlinarith

def signChoice (d : ℝ) := if d = 5.5 then (1:ℝ) else -1

def target (d : ℝ) (p : ℂ) := exp (-d*p + signChoice d * sqrtP p)

theorem sqrt_small : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ScaleLimit.id_zero.sqrt,ScaleLimit.pos.mono fun _ h => Real.sqrt_pos.mpr h⟩

theorem target_flat (hd : 0 ≤ d) : FlatTarget (target d) := by
  intro n
  have h₀ := ScaleLimit.exponential (ξ := 0.5) (by norm_num) 1 ((2*n:ℕ):ℝ)
  filter_upwards [ScaleLimit.pos,ScaleLimit.mul_small 2 one_pos,sqrt_small.eventually h₀]
    with e he hs hu
  intro p hp
  obtain ⟨hr,hl,hb⟩ := root_bounds he hs.le hp
  refine ⟨((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul (sqrtP_smooth hr))).cexp,?_⟩
  rw [one_mul,Real.rpow_natCast,pow_mul,Real.sq_sqrt he.le] at hu
  apply le_trans _ hu.le
  rw [target,norm_exp,Real.exp_le_exp,add_re,neg_mul,neg_re,neg_div]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rw [signChoice]
  split
  · subst d
    linarith
  · linarith only [hl,mul_nonneg hd hr.le]

theorem real_target (he : 0 < e) (d : ℝ) :
    ‖target d (1/e)‖ = Real.exp ((-d + signChoice d * Real.sqrt e)/e) := by
  rw [target,norm_exp,← ofReal_one,← ofReal_div,sqrtP_real (by positivity),
    add_re,neg_mul,neg_re]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  congr 1
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
  have hs := Real.sqrt_pos.mpr he
  field_simp
  linear_combination -signChoice d * Real.sq_sqrt he.le

theorem target_test (hd : d ≤ 5.5) :
    Small fun e => Real.exp (-5.5/e) < ‖target d (1/e)‖ := by
  rcases hd.eq_or_lt with h|h
  · subst d
    filter_upwards [ScaleLimit.pos] with e he
    rw [real_target he,Real.exp_lt_exp,div_lt_div_iff_of_pos_right he,signChoice]
    simp [Real.sqrt_pos.mpr he]
  · filter_upwards [ScaleLimit.pos,((tendsto_nhdsWithin_iff.mp sqrt_small).1).eventually_lt_const
      (show 0 < 5.5-d by linarith)] with e he hs
    rw [real_target he,Real.exp_lt_exp,div_lt_div_iff_of_pos_right he,signChoice,ite_eq_right h.ne]
    linarith

theorem target_law (hb : b ∈ Icc (Real.sqrt 5) 4) : Law (target ((b^2-5)/2)) b := by
  let d := (b^2-5)/2
  have hp := (Real.sqrt_nonneg 5).trans hb.1
  have h₀ : 0 ≤ d := by
    unfold d
    linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) hb.1 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h₁ : d ≤ 5.5 := by unfold d; nlinarith [hb.2]
  refine ⟨target_flat h₀,target_test h₁,?_⟩
  have ht := (((tendsto_nhdsWithin_iff.mp sqrt_small).1).const_mul (-2*signChoice d)).const_add (b^2)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [ScaleLimit.pos] with e he
  rw [real_target he,Real.log_exp]
  unfold d
  field_simp
  ring

theorem construct (hb : b ∈ Icc (Real.sqrt 5) 4) :
    ∃ C, SmoothOne C ∧ ∃ x, Tendsto x (𝓝[>] 0) (𝓝 b) ∧
      (Small fun e => let D := smoothPair C e
        Planes.Actual (D.field e 1) e (-3) 4 ∧ Irreducible (D.field e 1) ∧ D.Hit e 1 (x e)) :=
  (target_law hb).solution ((Real.sqrt_nonneg _).trans hb.1)

end Prescribe
end Oscillator
end ReturnLaws
