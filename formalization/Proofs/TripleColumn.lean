module

public import Statement
public import Proofs.TripleEntry
public import Proofs.Damping
public import Proofs.NearVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The physical column normalized at the terminal entrance -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

def column (B : Op 3) (e d x : ℝ) := (system B d).V e x u output

@[simp] theorem column_start (B : Op 3) (e d : ℝ) : column B e d u = output := by
  simp [column,V_self]

theorem column_bound (B : Op 3) (he : 0 < e) (d : ℝ) (hx : x ∈ Icc u (0.64 : ℝ)) :
    ‖column B e d x‖ ≤ L B :=
  V_bound B d he (by norm_num [u]) hx.2 hx.1 _ output_norm

def gap (d : ℝ) (i : Fin 3) (x : ℝ) := 2*x+1 - (system 0 d).rate i x

theorem gap_cont (d : ℝ) (i : Fin 3) : Continuous (gap d i) := by
  unfold gap
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,rate₀,rate₁,rate₂] <;> fun_prop

theorem gap_large (hd : |d| ≤ 1/4) {i : Fin 3} (hi : i ≠ 2) (hx : u ≤ x) :
    1 ≤ gap d i x := by
  unfold u at hx
  fin_cases i <;> simp [gap] at * <;> linarith [(abs_le.mp hd).2]

theorem column_deriv (B : Op 3) (e : ℝ) (hd : |d| ≤ 1/4) (i : Fin 3)
    (hx : x ∈ Icc u v) :
    HasDerivWithinAt (fun t => column B e d t i)
      ((1/e) * (-gap d i x * column B e d x i + e * B (column B e d x) i)) (Icc u v) x := by
  have h := (coordinate i).hasFDerivAt.comp_hasDerivWithinAt x
    (V_deriv B d e output (left_mem_Icc.mpr (hx.1.trans hx.2)) hx)
  have htop : (system B d).topRate x = 2*x+1 :=
    top_right (by linarith [max_small hd,show (0.55:ℝ) ≤ x from hx.1])
  change HasDerivWithinAt (fun t => column B e d t i) (forcing B d e x (column B e d x) i)
    (Icc u v) x at h
  convert h using 1
  rw [forcing,sub_apply,smul_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,coord_A,htop]
  change _ = (1/e) * ((system 0 d).rate i x * column B e d x i + e * B (column B e d x) i -
    (2*x+1)*column B e d x i)
  unfold gap
  ring

theorem column_off (B : Op 3) (he : 0 < e) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc u (0.64 : ℝ)) {i : Fin 3} (hi : i ≠ 2) :
    |column B e d x i| ≤ e * (‖B‖ * L B) := by
  have hL := L_pos B
  apply abs_damped (f := fun t => column B e d t i) he hx.1 (gap_cont d i).continuousOn
  · rw [column_start,show output i = 0 by
      fin_cases i <;> simp at *]
    rw [abs_zero]
    positivity
  intro t ht
  refine ⟨_,column_deriv B e hd i ht,?_⟩
  rw [← mul_assoc,mul_one_div_cancel he.ne',one_mul,neg_mul,add_right_comm,neg_add_cancel,zero_add,
    abs_mul,abs_of_pos he]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (gap_large hd hi ht.1))
  exact mul_le_mul_of_nonneg_left ((trans_abs _ _ _).trans
    (mul_le_mul_of_nonneg_left (column_bound B he d ⟨ht.1,ht.2.trans hx.2⟩)
      (norm_nonneg _))) he.le

theorem column_transverse (B : Op 3) (he : 0 < e) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc u (0.64 : ℝ)) :
    ‖column B e d x - column B e d x 2 • output‖ ≤ 2 * (e * (‖B‖ * L B)) := by
  apply (norm_three _).trans
  simp [PiLp.sub_apply,PiLp.smul_apply]
  linarith only [column_off B he hd hx (i := 0) (by decide),
    column_off B he hd hx (i := 1) (by decide)]

theorem column_top (hB : Coupled B) (he : 0 < e) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc u (0.64 : ℝ)) :
    |column B e d x 2 - 1| ≤ ‖B‖ * (2 * (e * (‖B‖ * L B))) := by
  let K := ‖B‖ * (2 * (e * (‖B‖ * L B)))
  have h := norm_increment (f := fun t => column B e d t 2) (r := fun _ => K)
    (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1 continuousOn_const
  suffices h' : ‖column B e d x 2 - column B e d u 2‖ ≤ ∫ _ in u..x, K by
    rw [column_start,out₂,Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] at h'
    have := L_pos B
    exact h'.trans (mul_le_of_le_one_left (by unfold K; positivity)
      (by linarith [hx.2,show u = 0.55 by rfl]))
  apply h
  intro t ht
  have hp := column_deriv B e hd 2 ht
  rw [gap,rate₂,sub_self,neg_zero,zero_mul,zero_add,← mul_assoc,
    one_div_mul_cancel he.ne',one_mul] at hp
  refine ⟨_,hp,?_⟩
  have hb : B output 2 = 0 := by rw [output,← mat_entry,hB]
  have hh := trans_abs B (column B e d t - column B e d t 2 • output) 2
  have hmul := hh.trans (mul_le_mul_of_nonneg_left
    (column_transverse B he hd ⟨ht.1,ht.2.trans hx.2⟩) (norm_nonneg _))
  simpa [map_sub,map_smul,PiLp.smul_apply,hb,Real.norm_eq_abs,K] using hmul

theorem column_close (hB : Coupled B) (he : 0 < e) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc u (0.64 : ℝ)) :
    ‖column B e d x - output‖ ≤ colK B * e := by
  apply (norm_three _).trans
  simp only [PiLp.sub_apply,out₀,out₁,out₂,sub_zero]
  unfold colK
  linarith only [he,column_top hB he hd hx,column_off B he hd hx (i := 0) (by decide),
    column_off B he hd hx (i := 1) (by decide)]

theorem den_close (hB : Coupled B) (he : 0 < e) (hd : |d| ≤ 1/4)
    (hv : v ∈ Icc u (0.64 : ℝ)) :
    |den B v e d - 1| ≤ colK B * e := by
  have h := (coord_abs _ 2).trans (column_close hB he hd hv)
  simpa only [PiLp.sub_apply,out₂,den,column] using h

theorem Regime.den_bounds (r : Regime B e) (hB : Coupled B) (hd : |d| ≤ 1/4)
    (hv : v ∈ Icc u (0.64 : ℝ)) :
    den B v e d ∈ Icc (1/2 : ℝ) 2 := by
  have h := abs_le.mp ((den_close hB r.pos hd hv).trans r.narrow)
  constructor <;> linarith only [h.1,h.2]

theorem Regime.den_pos (r : Regime B e) (hB : Coupled B) (hd : |d| ≤ 1/4)
    (hv : v ∈ Icc u (0.64 : ℝ)) :
    0 < den B v e d := (by norm_num : (0:ℝ)<1/2).trans_le (r.den_bounds hB hd hv).1

end Triple
end ReturnLaws
