module

public import Statement
public import Proofs.NearIntegral
public import Proofs.Comparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Real-linear two-plane evolution and diagonal normalization -/

namespace Oscillation
open Complex
open scoped ComplexConjugate

variable {D : Oscillation} {u v M c ν x e : ℝ} {y : ℂ}

theorem field_add (D : Oscillation) (e x : ℝ) (y z : Planes) :
    D.field e x (y+z) = D.field e x y + D.field e x z := by
  ext i : 1
  simp [field,Fin.sum_univ_two]
  ring

theorem field_real_smul (D : Oscillation) (e x r : ℝ) (y : Planes) :
    D.field e x (r • y) = r • D.field e x y := by
  ext i : 1
  simp [field,Fin.sum_univ_two,real_smul]
  ring

theorem Hyp.actual (h : D.Hyp u v M c ν) (e : ℝ) : Planes.Actual (D.field e) e (-u) v := by
  refine Planes.actual_of_linear e (fun y => ?_) (D.field_add e) (D.field_real_smul e)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have h₁ (i) := (h.mu i).1.continuousOn
  have h₂ (i j) := (h.direct i j).1.continuousOn
  have h₃ (i j) := (h.cross i j).1.continuousOn
  change ContinuousOn (fun x => D.μ i x * y i + e * ∑ j,
    (D.b i j x * y j + D.c i j x * conj (y j))) _
  simp only [Fin.sum_univ_two]
  fun_prop

def rate (D : Oscillation) (x : ℝ) := max (D.μ 0 x).re (D.μ 1 x).re

def gap (D : Oscillation) (i : Fin 2) (x : ℝ) := D.rate x - (D.μ i x).re

def wave (D : Oscillation) (u e : ℝ) (y : ℂ) (i : Fin 2) (x : ℝ) :=
  ↑(discount D.rate e x (-u)) * Planes.flow (D.field e) e (-u) (pair y 0) x i

def size (D : Oscillation) (u e : ℝ) (y : ℂ) (x : ℝ) :=
  ‖D.wave u e y 0 x‖ + ‖D.wave u e y 1 x‖

def interaction (D : Oscillation) (u e : ℝ) (y : ℂ) (i : Fin 2) (x : ℝ) :=
  ∑ j, (D.b i j x * D.wave u e y j x + D.c i j x * conj (D.wave u e y j x))

def orderZero (D : Oscillation) (e : ℝ) (i : Fin 2) (x : ℝ) :=
  (D.μ i x - D.rate x) / (e:ℂ)

def diagonal (D : Oscillation) (e : ℝ) (i : Fin 2) (x : ℝ) :=
  D.orderZero e i x + D.b i i x

def kernel (D : Oscillation) (e : ℝ) (i : Fin 2) (t s : ℝ) :=
  exp (∫ x in s..t, D.diagonal e i x)

theorem gap_nonneg (D : Oscillation) (i : Fin 2) (x : ℝ) : 0 ≤ D.gap i x := by
  unfold gap rate
  fin_cases i <;> simp

theorem Hyp.c_rate (h : D.Hyp u v M c ν) : ContinuousOn D.rate (Icc (-u) v) :=
  (continuous_re.comp_continuousOn (h.mu 0).1.continuousOn).sup
    (continuous_re.comp_continuousOn (h.mu 1).1.continuousOn)

theorem Hyp.c_gap (h : D.Hyp u v M c ν) (i : Fin 2) :
    ContinuousOn (D.gap i) (Icc (-u) v) :=
  h.c_rate.sub (continuous_re.comp_continuousOn (h.mu i).1.continuousOn)

theorem Hyp.c_diag (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2) :
    ContinuousOn (D.diagonal e i) (Icc (-u) v) :=
  (((h.mu i).1.continuousOn.sub (continuous_ofReal.comp_continuousOn h.c_rate)).div_const
    _).add (h.direct i i).1.continuousOn


theorem Hyp.initial (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (e : ℝ) (y : ℂ) (i : Fin 2) :
    D.wave u e y i (-u) = pair y 0 i := by
  rw [wave,(h.actual e _ (left_mem_Icc.mpr (band hu hv).le) _).1]
  simp

theorem Hyp.ode (h : D.Hyp u v M c ν) (he : 0 < e) (y : ℂ) (i : Fin 2)
    (hx : x ∈ Icc (-u) v) :
    HasDerivWithinAt (D.wave u e y i)
      (D.orderZero e i x * D.wave u e y i x + D.interaction u e y i x) (Icc (-u) v) x := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have h₁ := (discount_forward h.c_rate e hx ha).ofReal_comp
  have h₂ := planes_coord ((h.actual e (-u) ha (pair y 0)).2.1 x hx) i
  convert h₁.fun_mul h₂ using 1
  · rfl
  have hne : (e:ℂ) ≠ 0 := ofReal_ne_zero.mpr he.ne'
  simp only [orderZero,interaction,wave,field,Fin.sum_univ_two,PiLp.smul_apply,
    real_smul,ofReal_mul,ofReal_div,ofReal_neg,ofReal_one,map_mul,conj_ofReal]
  field_simp
  ring

theorem Hyp.c_wave (h : D.Hyp u v M c ν) (he : 0 < e) (y : ℂ) (i : Fin 2) :
    ContinuousOn (D.wave u e y i) (Icc (-u) v) :=
  fun _ hx => (h.ode he y i hx).continuousWithinAt

theorem Hyp.c_size (h : D.Hyp u v M c ν) (he : 0 < e) (y : ℂ) :
    ContinuousOn (D.size u e y) (Icc (-u) v) :=
  (h.c_wave he y 0).norm.add (h.c_wave he y 1).norm

theorem size_pos (D : Oscillation) (u e : ℝ) (y : ℂ) (x : ℝ) : 0 ≤ D.size u e y x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem wave_size (D : Oscillation) (u e : ℝ) (y : ℂ) (i : Fin 2) (x : ℝ) :
    ‖D.wave u e y i x‖ ≤ D.size u e y x := by
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem Hyp.interaction_le (h : D.Hyp u v M c ν) (e : ℝ) (y : ℂ) (i : Fin 2)
    (hx : x ∈ Icc (-u) v) :
    ‖D.interaction u e y i x‖ ≤ 2*M*D.size u e y x := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, 2*M*‖D.wave u e y j x‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,norm_conj,two_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ((h.direct i j).bound hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ((h.cross i j).bound hx) (norm_nonneg _))
    _ = _ := by rw [size,mul_add,Fin.sum_univ_two]

theorem Hyp.c_interaction (h : D.Hyp u v M c ν) (he : 0 < e) (y : ℂ) (i : Fin 2) :
    ContinuousOn (D.interaction u e y i) (Icc (-u) v) := by
  unfold interaction
  exact continuousOn_finsetSum _ fun j _ =>
    ((h.direct i j).1.continuousOn.mul (h.c_wave he y j)).add
      ((h.cross i j).1.continuousOn.mul (continuous_conj.comp_continuousOn (h.c_wave he y j)))

end Oscillation
end ReturnLaws

