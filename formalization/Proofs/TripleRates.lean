module

public import Statement
public import Proofs.OrderedUpper

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Geometry of the three affine branches -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

@[simp] theorem rate₀ (B : Op 3) (d t : ℝ) : (system B d).rate 0 t = -1 := by
  simp [system]
@[simp] theorem rate₁ (B : Op 3) (d t : ℝ) : (system B d).rate 1 t = t+d := by simp [system]
@[simp] theorem rate₂ (B : Op 3) (d t : ℝ) : (system B d).rate 2 t = 2*t+1 := by
  simp [system]; ring

theorem top_eq (B : Op 3) (d x : ℝ) :
    (system B d).topRate x = max (-1) (max (x+d) (2*x+1)) := by
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp
  · have h := (system B d).le_top
    refine max_le ?_ (max_le ?_ ?_)
    · simpa only [rate₀] using h 0 x
    · simpa only [rate₁] using h 1 x
    · simpa only [rate₂] using h 2 x

theorem top_same (B : Op 3) (d : ℝ) : (system B d).topRate = (system 0 d).topRate := rfl

theorem top_cont (B : Op 3) (d : ℝ) : Continuous (system B d).topRate := by
  simp_rw [show (system B d).topRate = fun x => max (-1) (max (x+d) (2*x+1))
    from funext (top_eq _ _)]
  fun_prop

theorem top_left (hx : x ≤ -1 - max d 0) : (system B d).topRate x = -1 := by
  rw [top_eq,max_eq_left (max_le (by linarith [le_max_left d 0])
    (by linarith [le_max_right d 0]))]

theorem top_right (hx : -1 + max d 0 ≤ x) : (system B d).topRate x = 2*x+1 := by
  rw [top_eq,max_eq_right (by linarith [le_max_left d 0] : x+d ≤ 2*x+1),
    max_eq_right (by linarith [le_max_right d 0])]

theorem top_middle (hx : x ∈ Icc (-1 - max d 0) (-1 + max d 0)) :
    (system B d).topRate x = x + max d 0 := by
  rw [top_eq]
  rcases le_total 0 d with hp|hp
  · rw [max_eq_left hp] at hx ⊢
    rw [max_eq_left (by linarith [hx.2] : 2*x+1 ≤ x+d),max_eq_right (by linarith [hx.1])]
  · rw [max_eq_right hp] at hx ⊢
    have : x = -1 := by linarith [hx.1,hx.2]
    rw [this]
    exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith)))
      (le_max_of_le_left (by linarith))


theorem S_global (d : ℝ) : Continuous (S d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply HasDerivAt.continuousAt (f' := (system 0 d).topRate x)
  exact intervalIntegral.integral_hasDerivAt_right
    ((top_cont 0 d).intervalIntegrable _ _) (top_cont 0 d).aestronglyMeasurable.stronglyMeasurableAtFilter
    (top_cont 0 d).continuousAt

theorem max_small (hd : |d| ≤ 1/4) : max d 0 ≤ 1/4 :=
  max_le ((le_abs_self _).trans hd) (by norm_num)

theorem S_formula (hd : |d| ≤ 1/4) (hx : -1 + max d 0 ≤ x) :
    S d x = x^2+x-1 + (max d 0)^2 := by
  let w := max d 0
  let l := -1 - w
  let r := -1 + w
  have hl : -2 ≤ l := by unfold l w; linarith [max_small hd]
  have hr : l ≤ r := by unfold l r w; linarith [le_max_right d 0]
  let f := (system 0 d).topRate
  have cf : Continuous f := top_cont _ _
  have h₁ : EqOn f (fun _ => -1) (uIcc (-2) l) := by
    rw [uIcc_of_le hl]
    exact fun _ ht => top_left ht.2
  have h₂ : EqOn f (fun t => t + w) (uIcc l r) := by
    rw [uIcc_of_le hr]
    exact fun _ ht => top_middle ht
  have h₃ : EqOn f (fun t => 2*t+1) (uIcc r x) := by
    rw [uIcc_of_le (show r ≤ x from hx)]
    exact fun _ ht => top_right ht.1
  change (∫ t in (-2)..x, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (cf.intervalIntegrable (-2) l) (cf.intervalIntegrable _ x),
      ← intervalIntegral.integral_add_adjacent_intervals
        (cf.intervalIntegrable l r) (cf.intervalIntegrable _ x),
      intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂,
      intervalIntegral.integral_congr h₃,
      intervalIntegral.integral_add (f := fun t => t) (continuous_id.intervalIntegrable l r) intervalIntegrable_const,
      intervalIntegral.integral_add (f := fun t => 2*t) ((continuous_const.mul continuous_id).intervalIntegrable r x)
        intervalIntegrable_const,intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const,integral_id,smul_eq_mul,l,r,w]
  ring


theorem b_bounds (hd : |d| ≤ 1/4) :
    0.58 < b d ∧ b d ≤ b 0 ∧ b 0 < 0.62 := by
  have h₀ := le_max_right d 0
  have h₁ := max_small hd
  have h₂ : (max d 0)^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ h₀ h₁ _
  have h₃ := Real.sq_sqrt (by linarith : 0 ≤ 5-4*(max d 0)^2)
  have h₄ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  simp only [b,max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
  refine ⟨?_,?_,?_⟩
  · nlinarith [Real.sqrt_nonneg (5-4*(max d 0)^2)]
  · linarith [Real.sqrt_le_sqrt (show 5-4*(max d 0)^2 ≤ 5 by nlinarith)]
  · nlinarith

theorem terminal_lt (hv : b 0 < v) : u < v := by
  have h := (b_bounds (by norm_num : |(0:ℝ)| ≤ 1/4)).1
  unfold u
  linarith

theorem S_b (hd : |d| ≤ 1/4) : S d (b d) = 0 := by
  rw [S_formula hd (by linarith [(b_bounds hd).1,max_small hd]),b]
  have h₁ := pow_le_pow_left₀ (le_max_right d 0) (max_small hd) 2
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 5-4*(max d 0)^2)]

theorem S_terminal (hd : |d| ≤ 1/4) (hx : u ≤ x) :
    S d x = x^2+x-1 + (max d 0)^2 := by
  unfold u at hx
  exact S_formula hd (by linarith [max_small hd])

theorem S_pre (hd : |d| ≤ 1/4) (hx : x ∈ Icc (-1.5) u) : S d x ≤ -0.085 := by
  rcases le_total (-0.5) x with hp|hp
  · rw [S_formula hd (by linarith [max_small hd])]
    have ht := hx.2
    unfold u at ht
    nlinarith [pow_le_pow_left₀ (le_max_right d 0) (max_small hd) 2]
  · have h := integral_upper_const (show -2 ≤ x by linarith [hx.1])
      (top_cont 0 d).continuousOn (c := -0.25)
    rcases le_total (-0.75) x with hq|hq
    · rw [S_formula hd (by linarith [max_small hd])]
      nlinarith [pow_le_pow_left₀ (le_max_right d 0) (max_small hd) 2]
    · apply le_trans (h ?_) (by linarith [hx.1])
      intro t ht
      rw [top_eq]
      exact max_le (by norm_num) (max_le (by linarith [ht.2,(abs_le.mp hd).2])
        (by linarith [ht.2]))

end Triple
end ReturnLaws
