module

public import Statement
public import Proofs.TripleContinuity
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Three-dimensional energies and normalization by the actual maximum -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

@[simp] theorem input_norm : ‖input‖ = 1 := norm_axis _
@[simp] theorem output_norm : ‖output‖ = 1 := norm_axis _
@[simp] theorem out₀ : output 0 = 0 := by simp [output,axis]
@[simp] theorem out₁ : output 1 = 0 := by simp [output,axis]
@[simp] theorem out₂ : output 2 = 1 := by simp [output,axis]

theorem sq_three (w : Vec 3) : ‖w‖^2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

theorem norm_three (w : Vec 3) : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_three]
  nlinarith [sq_abs (w 0),sq_abs (w 1),sq_abs (w 2),
    mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1)),
    mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 2)),
    mul_nonneg (abs_nonneg (w 1)) (abs_nonneg (w 2))]

theorem coord_abs (w : Vec 3) (i : Fin 3) : |w i| ≤ ‖w‖ := coord_le w i

theorem trans_abs (B : Op 3) (w : Vec 3) (i : Fin 3) :
    |B w i| ≤ ‖B‖ * ‖w‖ := (coord_abs _ _).trans (B.le_opNorm w)

theorem coord_A (B : Op 3) (d e x : ℝ) (w : Vec 3) (i : Fin 3) :
    (system B d).A e x w i = (system B d).rate i x * w i + e * B w i := by
  unfold Blocks.A
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [system]

def energy (B : Op 3) (d e x : ℝ) (w : Vec 3) := ⟪w, (system B d).A e x w⟫

theorem energy_eq (B : Op 3) (d e x : ℝ) (w : Vec 3) :
    energy B d e x w =
      -w 0 ^ 2 + (x+d)*w 1 ^ 2 + (2*x+1)*w 2 ^ 2 + e*⟪w,B w⟫ := by
  simp only [energy,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coord_A,rate₀,rate₁,rate₂]
  ring

theorem energy_le (B : Op 3) (d x : ℝ) (he : 0 < e) (w : Vec 3) :
    energy B d e x w ≤ ((system B d).topRate x + e*‖B‖) * ‖w‖ ^ 2 := by
  rw [energy_eq,add_mul ((system B d).topRate x),mul_assoc e]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (inner_B_le _ le_rfl _) he.le)
  rw [sq_three,mul_add,mul_add]
  have h := (system B d).le_top
  have h₀ := mul_le_mul_of_nonneg_right (h 0 x) (sq_nonneg (w 0))
  have h₁ := mul_le_mul_of_nonneg_right (h 1 x) (sq_nonneg (w 1))
  have h₂ := mul_le_mul_of_nonneg_right (h 2 x) (sq_nonneg (w 2))
  simp only [rate₀,rate₁,rate₂] at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂]


def forcing (B : Op 3) (d e x : ℝ) (w : Vec 3) :=
  (1/e) • (((system B d).A e x - (system B d).topRate x • 1) w)

theorem V_deriv (B : Op 3) (d e : ℝ) (w : Vec 3) {a b : ℝ}
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t => (system B d).V e t s w)
      (forcing B d e x ((system B d).V e x s w)) (Icc a b) x := by
  have hv := normEvol_forward (evolves_of_continuous (continuous_A B d e).continuousOn e)
    (top_cont B d).continuousOn hx hs
  simpa only [forcing,Blocks.V,smul_apply,mul_apply_eq_comp,map_zero,add_zero]
    using hv.clm_apply (hasDerivWithinAt_const x (Icc a b) w)

theorem V_self (B : Op 3) (d e s : ℝ) : (system B d).V e s s = 1 := by
  have h := (evolves_of_continuous ((continuous_A B d e).continuousOn (s := Icc s s)) e)
    s (left_mem_Icc.mpr le_rfl)
  simp [Blocks.V,normEvol,h.1]

theorem V_le (B : Op 3) (d : ℝ) (he : 0 < e) (hst : s ≤ t) (w : Vec 3) :
    ‖(system B d).V e t s w‖ ≤ Real.exp (‖B‖ * (t-s)) * ‖w‖ := by
  let W := fun x => (system B d).V e x s w
  have h₀ : W s = w := by simp [W,V_self]
  change ‖W t‖ ≤ _
  refine le_trans (energy_norm (v := W) (K := ‖B‖) hst ?_) (by rw [h₀])
  intro x hx
  refine ⟨_,V_deriv B d e w (left_mem_Icc.mpr hst) hx,?_⟩
  change ⟪W x,forcing B d e x (W x)⟫ ≤ _
  rw [forcing,real_inner_smul_right,sub_apply,smul_apply,show (1 : Op 3) (W x) = W x from rfl,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ← energy,one_div,inv_mul_le_iff₀ he]
  linarith only [energy_le B d x he (W x)]

def L (B : Op 3) := Real.exp (‖B‖*3)
theorem L_pos (B : Op 3) : 0 < L B := Real.exp_pos _

theorem V_bound (B : Op 3) (d : ℝ) (he : 0 < e) (hs : -2 ≤ s)
    (ht : t ≤ 0.64) (hst : s ≤ t) (w : Vec 3) (hw : ‖w‖ = 1) :
    ‖(system B d).V e t s w‖ ≤ L B := by
  apply (V_le B d he hst w).trans
  rw [hw,mul_one,L,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)


theorem y_deriv (B : Op 3) (δ e d x : ℝ) :
    HasDerivAt (y B δ e d) ((1/e) • (system B d).A e x (y B δ e d x)) x := by
  unfold y
  rw [map_smul,smul_comm (1/e) δ]
  exact
    (continuous_solution_deriv (continuous_A B d e) (-2) e x input).const_smul δ

theorem y_cont (B : Op 3) (δ e d : ℝ) : Continuous (y B δ e d) :=
  continuous_iff_continuousAt.mpr (fun x => (y_deriv _ _ _ _ x).continuousAt)

theorem y_start (B : Op 3) (δ e d : ℝ) : y B δ e d (-2) = δ • input := by
  have h := (evolves_of_continuous (continuous_A B d e).continuousOn e).self
    (show (-2:ℝ) ∈ Icc (-2) (-2) by simp)
  simp [y,h]

theorem y_ne (B : Op 3) (hδ : 0 < δ) (e d : ℝ) (hx : -2 ≤ x) :
    y B δ e d x ≠ 0 := by
  have h := evolves_of_continuous ((continuous_A B d e).continuousOn (s := Icc (-2) x)) e
  have ha := left_mem_Icc.mpr hx
  intro h₀
  have hz := congrArg (evol ((system B d).A e) e (-2) x) h₀
  rw [map_zero,y,map_smul,← mul_apply_eq_comp,h.chain ha (right_mem_Icc.mpr hx) ha,
    h.self ha] at hz
  have hb := congrArg norm hz
  simp [norm_smul,hδ.ne'] at hb

theorem y_normal (B : Op 3) (δ e d x : ℝ) :
    y B δ e d x = (δ * Real.exp (S d x/e)) • (system B d).V e x (-2) input := by
  rw [y,Blocks.V,normEvol,smul_apply,smul_smul,S,top_same B,neg_div,Real.exp_neg,
    mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one]

theorem y_bound (B : Op 3) (hδ : 0 < δ) (d : ℝ) (he : 0 < e)
    (hx : x ∈ Icc (-2) (0.64 : ℝ)) :
    ‖y B δ e d x‖ ≤ δ * L B * Real.exp (S d x/e) := by
  rw [y_normal,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_right_comm δ (L B)]
  exact mul_le_mul_of_nonneg_left (V_bound B d he le_rfl hx.2 hx.1 input input_norm)
    (by positivity)

end Triple
end ReturnLaws
