module

public import Statement
public import Proofs.MassIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## One-term tail approximation with a quantitative remainder for arbitrary power -/

namespace LaplaceTail
variable {k : ℕ} {σ b x y a C : ℝ} {g : ℝ → ℝ}

def kernel (k : ℕ) (b σ x : ℝ) := Real.exp (σ*b*x^(k+1))
def lead (k : ℕ) (b σ x : ℝ) := kernel k b σ x / (((k:ℝ)+1)*b*x^k)
def next (k : ℕ) (b σ x : ℝ) := lead k b σ x / x^(k+1)
def coeff (k : ℕ) (b : ℝ) := (k:ℝ) / (((k:ℝ)+1)*b)
def remainder (k : ℕ) (b σ : ℝ) (g : ℝ → ℝ) (x : ℝ) := g x - lead k b σ x

theorem lead_pos (hb : 0 < b) (hx : 0 < x) (k : ℕ) (σ : ℝ) : 0 < lead k b σ x :=
  div_pos (Real.exp_pos _) (by positivity)

theorem next_pos (hb : 0 < b) (hx : 0 < x) (k : ℕ) (σ : ℝ) : 0 < next k b σ x :=
  div_pos (lead_pos hb hx k σ) (by positivity)

theorem kernel_deriv (k : ℕ) (b σ x : ℝ) : HasDerivAt (kernel k b σ)
    (kernel k b σ x * (σ*b*(((k:ℝ)+1)*x^k))) x := by
  apply ((((hasDerivAt_id' x).pow (k+1)).const_mul (σ*b)).exp).congr_deriv
  simp [kernel]

theorem lead_deriv (hb : 0 < b) (hx : 0 < x) (k : ℕ) (σ : ℝ) :
    HasDerivAt (lead k b σ)
      ((σ-coeff k b / x^(k+1))*kernel k b σ x) x := by
  have hh : HasDerivAt (fun y => y^k) ((k:ℝ)*x^k/x) x := by
    apply ((hasDerivAt_id' x).pow k).congr_deriv
    cases k with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,mul_one,pow_succ]; field_simp
  apply ((kernel_deriv k b σ x).div (hh.const_mul (((k:ℝ)+1)*b)) (by positivity)).congr_deriv
  unfold coeff
  rw [pow_succ _ k]
  field_simp

theorem next_deriv (hb : 0 < b) (hx : 0 < x) (k : ℕ) (σ : ℝ) :
    HasDerivAt (next k b σ)
      ((σ-(coeff k b + 1/b) / x^(k+1))*(kernel k b σ x / x^(k+1))) x := by
  apply ((lead_deriv hb hx k σ).div ((hasDerivAt_id' x).pow (k+1))
    (by change x^(k+1) ≠ 0; positivity)).congr_deriv
  simp only [Pi.pow_apply,Nat.cast_succ,Nat.succ_sub_one,mul_one,lead,pow_succ _ k]
  field_simp
  ring

theorem remainder_deriv (hb : 0 < b) (hx : 0 < x)
    (hg : HasDerivAt g (σ*kernel k b σ x) x) :
    HasDerivAt (remainder k b σ g)
      (coeff k b * (kernel k b σ x / x^(k+1))) x := by
  apply (hg.sub (lead_deriv hb hx k σ)).congr_deriv
  ring


theorem coeff_nonneg (hb : 0 < b) (k : ℕ) : 0 ≤ coeff k b := by unfold coeff; positivity

theorem compare (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (hg : ∀ x, HasDerivAt g (σ * kernel k b σ x) x) (hx : 0 < x)
    (h₀ : 1 ≤ x) (hl : 2*(coeff k b+1/b) ≤ x) (hxy : x ≤ y) :
    remainder k b σ g x ≤ remainder k b σ g y ∧
    remainder k b σ g y - remainder k b σ g x ≤
      σ*(2*coeff k b)*(next k b σ y-next k b σ x) := by
  have hc := coeff_nonneg hb k
  have ha := left_mem_Icc.mpr hxy
  have hz := right_mem_Icc.mpr hxy
  constructor
  · apply mono_of_slope (f := remainder k b σ g) _ ha hz hxy
    intro t ht
    have ht' := hx.trans_le ht.1
    refine ⟨_,(remainder_deriv hb ht' (hg t)).hasDerivWithinAt,?_⟩
    exact mul_nonneg hc (div_nonneg (Real.exp_pos _).le (by positivity))
  have hh : remainder k b σ g y - σ*(2*coeff k b)*next k b σ y ≤
      remainder k b σ g x - σ*(2*coeff k b)*next k b σ x := by
    apply anti_of_slope (f := fun u => remainder k b σ g u - σ*(2*coeff k b)*next k b σ u)
      _ ha hz hxy
    intro t ht
    have ht' := hx.trans_le ht.1
    have ha' : (coeff k b+1/b)/t^(k+1) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hl,ht.1,le_self_pow₀ (h₀.trans ht.1) (by omega : k+1 ≠ 0)]
    have hu : 1/2 ≤ σ*(σ-(coeff k b+1/b)/t^(k+1)) := by
      have hh' : 0 ≤ (coeff k b+1/b)/t^(k+1) := by positivity
      rcases hσ with rfl|rfl <;> linarith only [ha',hh']
    have hf : 0 ≤ kernel k b σ t/t^(k+1) := div_nonneg (Real.exp_pos _).le (by positivity)
    refine ⟨_,((remainder_deriv hb ht' (hg t)).sub
      ((next_deriv hb ht' k σ).const_mul (σ*(2*coeff k b)))).hasDerivWithinAt,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hc hf)]
  linarith only [hh]


theorem lead_zero (hb : 0 < b) (hk : 0 < k) : Tendsto (lead k b (-1)) atTop (𝓝 0) := by
  apply Tendsto.div_atTop (f := kernel k b (-1)) (a := 0)
  · apply Real.tendsto_exp_atBot.comp
    exact (tendsto_pow_atTop (by omega : k+1 ≠ 0)).const_mul_atTop_of_neg (by
      change (-1:ℝ)*b < 0
      linarith)
  exact (tendsto_pow_atTop hk.ne').const_mul_atTop (by positivity)

theorem left (hb : 0 < b) (hk : 0 < k)
    (hg : ∀ x, HasDerivAt g (-1 * kernel k b (-1) x) x) (hl : Tendsto g atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop,
      |g x - lead k b (-1) x| ≤ C * next k b (-1) x := by
  have hr : Tendsto (remainder k b (-1) g) atTop (𝓝 0) := by
    have hm := hl.sub (lead_zero hb hk)
    rw [sub_zero] at hm
    exact hm
  have hn : Tendsto (next k b (-1)) atTop (𝓝 0) :=
    (lead_zero hb hk).div_atTop (tendsto_pow_atTop (by omega : k+1 ≠ 0))
  have hc := coeff_nonneg hb k
  refine ⟨2*coeff k b + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(coeff k b + 1/b))]
    with x hx hh
  have he := zero_lt_one.trans_le hx
  have ha {y : ℝ} (hy : x ≤ y) := compare hb (Or.inr rfl) hg he hx hh hy
  have hm : remainder k b (-1) g x ≤ 0 :=
    ge_of_tendsto hr ((eventually_ge_atTop x).mono fun _ hy => (ha hy).1)
  have hv := le_of_tendsto_of_tendsto (hr.sub_const (remainder k b (-1) g x))
    ((hn.sub_const (next k b (-1) x)).const_mul (-1*(2*coeff k b)))
    ((eventually_ge_atTop x).mono fun _ hy => (ha hy).2)
  change |remainder k b (-1) g x| ≤ _
  rw [abs_of_nonpos hm]
  linarith only [hv,next_pos hb he k (-1)]


theorem right (hb : 0 < b) (hk : 0 < k)
    (hg : ∀ x, HasDerivAt g (1 * kernel k b 1 x) x) :
    ∃ C > 0, ∀ᶠ x in atTop, |g x - lead k b 1 x| ≤ C * next k b 1 x := by
  let a := max 1 (2*(coeff k b + 1/b))
  have ha : 1 ≤ a := le_max_left _ _
  have he := zero_lt_one.trans_le ha
  have hl : 2*(coeff k b + 1/b) ≤ a := le_max_right _ _
  have hc : 0 < coeff k b := by
    unfold coeff
    positivity
  have hn := next_pos hb he k 1
  let R := |remainder k b 1 g a| / next k b 1 a
  have hR : 0 ≤ R := div_nonneg (abs_nonneg _) hn.le
  refine ⟨R+2*coeff k b,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  obtain ⟨hp,hq⟩ := compare hb (Or.inl rfl) hg he ha hl hx
  have h₁ : next k b 1 a ≤ next k b 1 x :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hp).trans hq) (by positivity))
  have h₂ : |remainder k b 1 g a| ≤ R*next k b 1 x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hR)
    unfold R
    rw [div_mul_cancel₀ _ hn.ne']
  change |remainder k b 1 g x| ≤ _
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp h₂).1,hp,mul_pos hc (next_pos hb (he.trans_le hx) k 1)]
  linarith only [(abs_le.mp h₂).2,hq,mul_pos hc hn]

theorem log_error (hk : 0 < k) (hb : 0 < b) (C : ℝ)
    (hg : ∀ᶠ x in atTop, |g x - lead k b σ x| ≤ C * next k b σ x) :
    ∀ᶠ x in atTop, |Real.log (g x / lead k b σ x)| ≤ 2*C/x^(k+1) ∧
      g x ≤ 2*lead k b σ x := by
  filter_upwards [hg,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*C),
    eventually_ge_atTop (1:ℝ)] with x hx hp hh h₀
  have hh' : C/x^(k+1) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,le_self_pow₀ h₀ (by omega : k+1 ≠ 0)]
  have hl := lead_pos hb hp k σ
  have hv : |g x / lead k b σ x - 1| ≤ C/x^(k+1) := by
    rw [div_sub_one hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl]
    exact hx.trans_eq (by unfold next; ring)
  have h₁ := ScaleLimit.log_near hh' hv
  refine ⟨h₁.2.trans_eq (by ring),?_⟩
  exact (div_le_iff₀ hl).mp (by linarith only [hh',(abs_le.mp hv).2])

end LaplaceTail
end ReturnLaws
