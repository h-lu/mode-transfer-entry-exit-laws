module

public import Statement
public import Proofs.SmoothLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The real inverse is unique in the entire frequency band -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}

def abscissa (j : ℤ) (x : ℂ) := Real.pi*j+x.im/2

def curve (a p : ℝ) := a^2/p - 4*p - Real.log p

theorem curve_anti (a : ℝ) : StrictAntiOn (curve a) (Ioi 0) := by
  intro p hp q _ hpq
  have h := div_le_div_of_nonneg_left (sq_nonneg a) (show 0 < p from hp) hpq.le
  unfold curve
  linarith only [h,hpq,Real.log_lt_log hp hpq]

theorem Coord.a_eq (h : Coord j x e ν) : abscissa j x = ν*(1/e) := by
  unfold abscissa
  linarith only [h.2.2.2]

theorem Coord.on_curve (h : Coord j x e ν) : curve (abscissa j x) (1/e) = 2*x.re := by
  have he := h.1
  rw [curve,h.a_eq,mul_pow,sq (1/e),← mul_assoc,
    mul_div_cancel_right₀ _ (one_div_ne_zero he.ne')]
  linarith only [h.2.2.1]

theorem Coord.unique (h : Coord j x e ν) (h' : Coord j x s t) : (e,ν) = (s,t) := by
  have he := h.1
  have hs := h'.1
  have hh := (curve_anti (abscissa j x)).injOn (show 1/e ∈ Ioi (0:ℝ) from one_div_pos.mpr he)
    (show 1/s ∈ Ioi (0:ℝ) from one_div_pos.mpr hs) (h.on_curve.trans h'.on_curve.symm)
  have heq : e = s := by simpa using hh
  subst s
  have hv := mul_right_cancel₀ (one_div_ne_zero he.ne') (h.a_eq.symm.trans h'.a_eq)
  exact Prod.ext rfl hv

theorem Coord.params (h : Coord j x e ν) : parameters j x = (e,ν) := by
  have hp : Coord j x (parameters j x).1 (parameters j x).2 :=
    Classical.epsilon_spec (p := fun t : ℝ × ℝ => Coord j x t.1 t.2) ⟨(e,ν),h⟩
  exact hp.unique h

theorem coord_of_curve (hp : 0 < p) (ha : 0 ≤ abscissa j x)
    (hh : curve (abscissa j x) p = 2*x.re) (hx : 2*x.re ≤ p) :
    Coord j x (1/p) (abscissa j x/p) := by
  let a := abscissa j x
  have heq : ((a/p)^2-4)*p - Real.log p = 2*x.re := by
    rw [← hh,curve,div_pow]
    unfold a
    field_simp
  have hn := div_nonneg ha hp.le
  have hu : a/p ≤ 5/2 := by
    have hs : (a/p)^2 ≤ 6 := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [heq,hx,Real.log_le_sub_one_of_pos hp]
    nlinarith
  refine ⟨one_div_pos.mpr hp,⟨hn,hu⟩,?_,?_⟩
  · rw [one_div_one_div]
    linarith only [heq]
  · rw [one_div_one_div,mul_assoc,div_mul_cancel₀ _ hp.ne']
    unfold abscissa; ring

structure Base (j : ℤ) (e ν : ℝ) : Prop where
  index : 1 < j
  coord : Coord j 0 e ν
  lower : (j:ℝ) ≤ 1/e
  upper : 1/e ≤ 2*j

theorem reference (hj : 1 < j) : ∃ e ν, Base j e ν := by
  have hj' : 1 < (j:ℝ) := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have ha : abscissa j 0 = Real.pi*j := by simp [abscissa]
  have h₁ : 0 ≤ curve (abscissa j 0) j := by
    rw [ha,curve,mul_pow]
    have hh : Real.pi^2 * (j:ℝ)^2 / j = Real.pi^2 * j := by field_simp
    rw [hh]
    nlinarith only [Real.log_le_sub_one_of_pos hp,hp,
      mul_le_mul_of_nonneg_right (show (9:ℝ) ≤ Real.pi^2 by nlinarith [Real.pi_gt_three]) hp.le]
  have h₂ : curve (abscissa j 0) (2*j) ≤ 0 := by
    rw [ha,curve,mul_pow]
    have hh : Real.pi^2 * (j:ℝ)^2 / (2*j) = Real.pi^2 * j / 2 := by field_simp
    rw [hh]
    nlinarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*j by linarith),
      mul_le_mul_of_nonneg_right (show Real.pi^2 ≤ (16:ℝ) by
        nlinarith [Real.pi_pos,Real.pi_lt_d2]) hp.le]
  have hc : ContinuousOn (curve (abscissa j 0)) (Icc (j:ℝ) (2*j)) := by
    intro s hs
    have hn := hp.trans_le hs.1
    unfold curve
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hn.ne')
  obtain ⟨p,hp',h⟩ := intermediate_value_Icc' (by linarith : (j:ℝ) ≤ 2*j) hc
    (show (0:ℝ) ∈ Icc (curve (abscissa j 0) (2*j)) (curve (abscissa j 0) j) from ⟨h₂,h₁⟩)
  have hp₀ := hp.trans_le hp'.1
  have he := coord_of_curve hp₀ (by rw [ha]; positivity) (by simpa using h) (by simpa using hp₀.le)
  exact ⟨_,_,hj,he,by rw [one_div_one_div]; exact hp'.1,by rw [one_div_one_div]; exact hp'.2⟩

theorem Base.pos (h : Base j e ν) : 0 < e := h.coord.1
theorem Base.freq (h : Base j e ν) : ν ∈ band := h.coord.2.1
theorem Base.large (h : Base j e ν) : 1 < (j:ℝ) := by exact_mod_cast h.index
theorem Base.jpos (h : Base j e ν) : 0 < (j:ℝ) := one_pos.trans h.large
theorem Base.jlog (h : Base j e ν) : 0 < Real.log j := Real.log_pos h.large

theorem Base.square (h : Base j e ν) : ν^2 - 4 = e*logScale e := by
  have he := h.pos
  have heq := h.coord.2.2.1
  rw [zero_re] at heq
  unfold logScale
  field_simp at heq
  linarith

theorem Base.near (h : Base j e ν) : 2 ≤ ν ∧ ν-2 ≤ e*logScale e := by
  have hl : 0 ≤ logScale e := Real.log_nonneg (h.large.le.trans h.lower)
  have h₁ : 2 ≤ ν := by nlinarith [h.freq.1,h.square,mul_nonneg h.pos.le hl]
  exact ⟨h₁,by nlinarith [h.square]⟩

theorem Base.phase (h : Base j e ν) : ν*(1/e) = Real.pi*j := by
  simpa only [abscissa,zero_im,zero_div,add_zero] using h.coord.a_eq.symm

theorem Base.e_bound (h : Base j e ν) : e ≤ 1/(j:ℝ) := by
  rw [le_div_iff₀ h.jpos,mul_comm]
  exact (le_div_iff₀ h.pos).mp h.lower

theorem Base.tiny {Q : ℝ → Prop} (h : Small Q) : ∀ᶠ j : ℤ in atTop,
    ∀ e ν, Base j e ν → Q e := by
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hb' : 0 < b := hb
  filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (1/b))] with j hj
  intro e ν h₀
  refine hsub ⟨h₀.pos,h₀.e_bound.trans_lt ?_⟩
  rw [div_lt_iff₀ h₀.jpos,mul_comm]
  exact (div_lt_iff₀ hb').mp hj

theorem Base.log_bound (h : Base j e ν) : logScale e ≤ 2*Real.log j := by
  have hj : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j from h.index)
  unfold logScale
  apply (Real.log_le_log (one_div_pos.mpr h.pos) h.upper).trans
  rw [Real.log_mul (by norm_num) h.jpos.ne']
  linarith only [Real.log_le_log (by norm_num) hj]

end Oscillator
end ReturnLaws
