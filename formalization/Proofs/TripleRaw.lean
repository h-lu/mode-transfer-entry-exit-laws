module

public import Statement
public import Proofs.TripleScaling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Lipschitz estimates under a change of the middle rate

In the new normalization the kernel acquires a single exponential for
time spent in the middle state. The accumulated duration of all such
segments is bounded by the entire length. -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
variable {f l : ℝ}

def unsigned (B : Op 3) := op fun i j => |mat B i j|

@[simp] theorem mat_unsigned (B : Op 3) (i j : Fin 3) :
    mat (unsigned B) i j = |mat B i j| := by simp [unsigned]

theorem Coupled.unsigned (hB : Coupled B) : Coupled (Triple.unsigned B) :=
  fun i => by rw [mat_unsigned,hB,abs_zero]

def liftFactor (e d : ℝ) (i : Fin 3) (x : ℝ) :=
  Real.exp ((F d i x - F 0 i x)/e)

def raw (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) (x : ℝ) :=
  liftFactor e d i x * path B e d p i x

def duration (i : Fin 3) (x t : ℝ) := if i = 1 then x-t else 0

def factor (e d : ℝ) (i j : Fin 3) (x t : ℝ) :=
  Real.exp (d * duration i x t / e) * weight e 0 i j t

theorem duration_le (i : Fin 3) (ht : t ≤ x) : duration i x t ∈ Icc (0:ℝ) (x-t) := by
  unfold duration
  split <;> exact ⟨by linarith, by linarith⟩

theorem factor_pos (e d : ℝ) (i j : Fin 3) (x t : ℝ) :
    0 < factor e d i j x t := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem factor_diff (he : 0 < e) (hdf : d ≤ f) (i j : Fin 3) (ht : t ≤ x) :
    |factor e f i j x t - factor e d i j x t| ≤
      ((f-d)*(x-t)/e) * factor e f i j x t := by
  have h := duration_le i ht
  let u := (f-d)*duration i x t/e
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (sub_nonneg.mpr hdf) h.1) he.le
  have hh : u ≤ (f-d)*(x-t)/e :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hdf)) he.le
  have h₁ : factor e d i j x t = Real.exp (-u) * factor e f i j x t := by
    rw [factor,factor,← mul_assoc,← Real.exp_add]
    congr 2
    unfold u
    ring
  rw [h₁,← one_sub_mul,abs_mul,abs_of_pos (factor_pos e f i j x t),
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-u),hh])
    (factor_pos _ _ _ _ _ _).le

theorem clift (e d : ℝ) (i : Fin 3) : Continuous (liftFactor e d i) :=
  ((((F_cont i).comp (continuous_const.prodMk continuous_id)).sub
    ((F_cont i).comp (continuous_const.prodMk continuous_id))).div_const _).rexp

theorem craw (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) : Continuous (raw B e d p i) :=
  (clift e d i).mul ((path_cont B e p i).comp (continuous_const.prodMk continuous_id))

theorem cfactor (e d : ℝ) (i j : Fin 3) (x : ℝ) : Continuous (factor e d i j x) := by
  have hc : Continuous (fun t => duration i x t) := by
    unfold duration
    split_ifs <;> fun_prop
  exact (((continuous_const.mul hc).div_const e).rexp).mul (cw _ _ _ _)


theorem factor_le (he : 0 < e) (hdf : d ≤ f) (i j : Fin 3) (ht : t ≤ x) :
    factor e d i j x t ≤ factor e f i j x t := by
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdf (duration_le i ht).1) he.le))
      (Real.exp_pos _).le

theorem factor_eq (e d : ℝ) (i j : Fin 3) (x t : ℝ) :
    liftFactor e d i x * weight e d i j t = factor e d i j x t * liftFactor e d j t := by
  rw [liftFactor,weight,factor,weight,liftFactor,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add]
  congr 1
  fin_cases i <;> simp [duration] <;> ring

@[simp] theorem raw_final (B : Op 3) (e d : ℝ) (p : ℕ) (x : ℝ) :
    raw B e d p 2 x = path B e d p 2 x := by simp [raw,liftFactor]

@[simp] theorem raw_zero (B : Op 3) (e d : ℝ) (i : Fin 3) (x : ℝ) :
    raw B e d 0 i x = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0 <;> simp [hi,raw,path,liftFactor]

def channel (B : Op 3) (e d : ℝ) (p : ℕ) (i j : Fin 3) (x t : ℝ) :=
  factor e d i j x t * raw B e d p j t

theorem cchannel (B : Op 3) (e d : ℝ) (p : ℕ) (i j : Fin 3) (x : ℝ) :
    Continuous (channel B e d p i j x) := (cfactor _ _ _ _ _).mul (craw _ _ _ _ _)

theorem raw_succ (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) (x : ℝ) :
    raw B e d (p+1) i x =
      ∑ j, mat B i j * ∫ t in (-2:ℝ)..x, channel B e d p i j x t := by
  rw [raw,path,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm,step,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [channel,raw]
  rw [← mul_assoc,factor_eq,mul_assoc]

theorem raw_abs (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) (hx : -2 ≤ x) :
    |raw B e d p i x| ≤ raw (unsigned B) e d p i x := by
  induction p generalizing x i with
  | zero => simp [raw_zero]; split <;> simp
  | succ p ih =>
    rw [raw_succ,raw_succ]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [mat_unsigned,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
    apply intervalIntegral.integral_mono_on hx ((cchannel _ _ _ _ _ _ _).abs.intervalIntegrable _ _)
      ((cchannel _ _ _ _ _ _ _).intervalIntegrable _ _)
    intro t ht
    rw [channel,channel,abs_mul,abs_of_pos (factor_pos _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (ih j ht.1) (factor_pos _ _ _ _ _ _).le

def diffK (e d f x : ℝ) := (f-d)*(x+2)/e

theorem diffK_nonneg (he : 0 < e) (hdf : d ≤ f) (hx : -2 ≤ x) :
    0 ≤ diffK e d f x :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hdf) (by linarith)) he.le

theorem channel_diff (B : Op 3) (he : 0 < e) (hdf : d ≤ f)
    (p : ℕ) (i j : Fin 3) (ht : t ∈ Icc (-2) x)
    (ih : |raw B e f p j t - raw B e d p j t| ≤
      diffK e d f t * raw (unsigned B) e f p j t) :
    |channel B e f p i j x t - channel B e d p i j x t| ≤
      diffK e d f x * channel (unsigned B) e f p i j x t := by
  have h₀ := raw_abs B e f p j ht.1
  have hh := mul_le_mul (factor_diff he hdf i j ht.2) h₀ (abs_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hdf)
      (sub_nonneg.mpr ht.2)) he.le) (factor_pos _ _ _ _ _ _).le)
  have h₁ := mul_le_mul (factor_le he hdf i j ht.2) ih (abs_nonneg _)
    (factor_pos _ _ _ _ _ _).le
  rw [channel,channel,channel,show ∀ a b c d : ℝ, a*b-c*d = (a-c)*b+c*(b-d)
    by intros; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (factor e d _ _ _ _),abs_of_pos (factor_pos _ _ _ _ _ _)]
  exact (add_le_add hh h₁).trans_eq (by unfold diffK; ring)

theorem raw_diff (B : Op 3) (he : 0 < e) (hdf : d ≤ f)
    (p : ℕ) (i : Fin 3) (hx : -2 ≤ x) :
    |raw B e f p i x - raw B e d p i x| ≤ diffK e d f x * raw (unsigned B) e f p i x := by
  induction p generalizing x i with
  | zero =>
    rw [raw_zero,raw_zero,raw_zero,sub_self,abs_zero]
    exact mul_nonneg (diffK_nonneg he hdf hx) (by split <;> simp)
  | succ p ih =>
    rw [raw_succ,raw_succ,raw_succ,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [mat_unsigned,← mul_sub,abs_mul,mul_left_comm (diffK _ _ _ _) |mat B i j|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have cf := cchannel B e f p i j x
    have cd := cchannel B e d p i j x
    rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
    apply intervalIntegral.integral_mono_on hx
      ((cf.fun_sub cd).abs.intervalIntegrable _ _)
      ((continuous_const.fun_mul (cchannel _ _ _ _ _ _ _)).intervalIntegrable _ _)
    intro t ht
    exact channel_diff B he hdf p i j ht (ih j ht.1)

end Triple
end ReturnLaws
