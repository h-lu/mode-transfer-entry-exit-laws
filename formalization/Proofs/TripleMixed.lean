module

public import Statement
public import Proofs.TripleColumn

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact mixed data for the three-mode system -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

theorem elapsed_eq (e x : ℝ) : elapsed e x = (x+2)/e := by
  rw [elapsed,intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,mul_one_div]

theorem elapsed_deriv (e x : ℝ) : HasDerivAt (elapsed e) (1/e) x := by
  rw [show elapsed e = fun t => (t+2)/e from funext (elapsed_eq e)]
  exact ((hasDerivAt_id' x).add_const _).div_const _

theorem ref_deriv (B : Op 3) (v δ e d x : ℝ) :
    HasDerivAt (reference B v δ e d)
      ((1/e) • (system B d).A e x (reference B v δ e d x)) x :=
  continuous_solution_deriv (continuous_A B d e) u e x _

theorem y_split (B : Op 3) (v δ e d : ℝ) (hx : u ≤ x) :
    y B δ e d x = reference B v δ e d x +
      (amp B v δ e d * Real.exp (S d x/e)) • column B e d x := by
  have hu : -2 ≤ u := by norm_num [u]
  have ha := left_mem_Icc.mpr (hu.trans hx)
  have hb : u ∈ Icc (-2) x := ⟨hu,hx⟩
  have hc := right_mem_Icc.mpr (hu.trans hx)
  have h := (evolves_of_continuous (continuous_A B d e).continuousOn e).chain hc hb ha
  have hS : S d u + (∫ t in u..x, (system B d).topRate t) = S d x :=
    integral_cut (top_cont B d).continuousOn ha hb hc
  have hmul : amp B v δ e d * Real.exp (S d x/e) *
      Real.exp (-(∫ t in u..x, (system B d).topRate t)/e) =
      Real.exp (S d u/e)*amp B v δ e d := by
    rw [mul_assoc,← Real.exp_add,← add_div,← hS,add_neg_cancel_right,mul_comm]
  rw [reference,map_sub,y,y,map_smul,← mul_apply_eq_comp,h,column,Blocks.V,normEvol,
    smul_apply,smul_smul,hmul,map_smul,sub_add_cancel]

theorem y_final (B : Op 3) (v δ e d : ℝ) :
    y B δ e d v 2 = δ * Real.exp (S d v/e) * D B v e d := by
  rw [y_normal,PiLp.smul_apply,smul_eq_mul,D]

theorem ref_v (hv : u ≤ v) (hne : den B v e d ≠ 0) (δ : ℝ) :
    reference B v δ e d v 2 = 0 := by
  have h := y_final B v δ e d
  rw [y_split B v δ e d hv,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,amp] at h
  change reference B v δ e d v 2 + (δ * D B v e d / den B v e d *
    Real.exp (S d v/e)) * den B v e d = _ at h
  rw [mul_right_comm (_ / _),div_mul_cancel₀ _ hne] at h
  linarith

theorem ref_u (B : Op 3) (v δ e d : ℝ) :
    reference B v δ e d u 0 = y B δ e d u 0 ∧
    reference B v δ e d u 1 = y B δ e d u 1 ∧
    amp B v δ e d = Real.exp (-S d u/e)*(y B δ e d u 2 - reference B v δ e d u 2) := by
  have h := y_split B v δ e d (le_refl u)
  rw [column_start] at h
  rw [h]
  simp [PiLp.smul_apply,neg_div,Real.exp_neg,mul_comm _ (Real.exp _)]

/-- A signed energy for the terminal boundary problem. -/
def mixedEnergy (k : ℝ) (w : Vec 3) := ‖w‖^2 - k * w 2 ^ 2

theorem coord_inner_lower (B : Op 3) (w : Vec 3) (i : Fin 3) :
    -(‖B‖ * ‖w‖^2) ≤ w i * B w i := by
  apply (abs_le.mp _).1
  rw [abs_mul]
  exact (mul_le_mul (coord_abs w i) (trans_abs B w i) (abs_nonneg _)
    (norm_nonneg _)).trans_eq (by ring)

theorem Regime.cone_slope (r : Regime B e) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc u (0.64:ℝ)) {k : ℝ} (hk : k ∈ Icc (2:ℝ) 4) (w : Vec 3) :
    energy B d e x w - k * w 2 * (system B d).A e x w 2 ≤ 0.9 * mixedEnergy k w := by
  have hk' : 0 ≤ k := by linarith [hk.1]
  have hw : e * ⟪w,B w⟫ - k * e * (w 2 * B w 2) ≤ 0.005 * ‖w‖^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (inner_B_le B le_rfl w) r.pos.le
    have h₂ := mul_le_mul_of_nonneg_left (coord_inner_lower B w 2)
      (mul_nonneg hk' r.pos.le)
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul hk.2 r.weak (mul_nonneg r.pos.le (norm_nonneg _)) (by norm_num))
      (sq_nonneg ‖w‖)
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right r.weak (sq_nonneg ‖w‖)]
  have hm := mul_le_mul_of_nonneg_right (show x+d ≤ 0.89 by
    linarith [hx.2,(abs_le.mp hd).2]) (sq_nonneg (w 1))
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (2.1:ℝ) ≤ 2*x+1 by
      linarith [show (0.55:ℝ) ≤ x from hx.1]) (show 0 ≤ k-1 by linarith [hk.1]))
    (sq_nonneg (w 2))
  rw [sq_three] at hw
  rw [energy_eq,coord_A,rate₂,mixedEnergy,sq_three]
  linarith only [hm,ht,hw,mul_le_mul_of_nonneg_right hk.1 (sq_nonneg (w 2)),
    sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]


theorem Regime.cone_compare (r : Regime B e) (hd : |d| ≤ 1/4)
    (hs : u ≤ s) (ht : t ≤ 0.64) (hst : s ≤ t) {k : ℝ} (hk : k ∈ Icc (2:ℝ) 4)
    (w : ℝ → Vec 3) (hw : ∀ x, HasDerivAt w ((1/e) • (system B d).A e x (w x)) x) :
    mixedEnergy k (w t) ≤ mixedEnergy k (w s) * Real.exp (2 * (0.9 * (t-s)/e)) := by
  have h : mixedEnergy k (w t) ≤ mixedEnergy k (w s) * Real.exp ((1.8/e)*t - (1.8/e)*s) := by
    apply exp_compare (f := fun x => mixedEnergy k (w x)) (g := fun x => (1.8/e)*x) hst
    intro x hx
    have hc : HasDerivAt (fun a => w a 2) ((1/e) * (system B d).A e x (w x) 2) x :=
      (coordinate 2).hasFDerivAt.comp_hasDerivAt x (hw x)
    refine ⟨_,_,((hw x).norm_sq.sub ((hc.pow 2).const_mul k)).hasDerivWithinAt,
      ((hasDerivAt_id' x).const_mul (1.8/e)).hasDerivWithinAt,?_⟩
    rw [real_inner_smul_right,← energy,show (2:ℕ)-1=1 by decide,pow_one]
    have h₀ := r.cone_slope hd ⟨hs.trans hx.1,hx.2.trans ht⟩ hk (w x)
    push_cast
    have he := r.pos
    field_simp
    linarith only [h₀]
  convert h using 3
  ring

theorem Regime.ref_bound_sq (r : Regime B e) (hB : Coupled B) (δ : ℝ) (hd : |d| ≤ 1/4)
    (hv : v ≤ 0.64) (hx : x ∈ Icc u v) :
    ‖reference B v δ e d x‖^2 ≤
      2 * ‖y B δ e d u‖^2 * Real.exp (2 * (0.9 * (x-u)/e)) := by
  let w := reference B v δ e d
  have hc : 0 ≤ mixedEnergy 4 (w x) := by
    have h := r.cone_compare hd hx.1 hv hx.2 (k := 4) (by constructor <;> norm_num)
      w (ref_deriv B v δ e d)
    have hz : w v 2 = 0 := ref_v (hx.1.trans hx.2)
      (r.den_pos hB hd ⟨hx.1.trans hx.2,hv⟩).ne' δ
    have h₀ : 0 ≤ mixedEnergy 4 (w v) := by simp [mixedEnergy,hz]
    exact nonneg_of_mul_nonneg_left (h₀.trans h) (Real.exp_pos _)
  have h₁ : mixedEnergy 2 (w u) ≤ ‖y B δ e d u‖^2 := by
    obtain ⟨ha,hb,_⟩ := ref_u B v δ e d
    rw [mixedEnergy,sq_three,sq_three]
    change w u 0 = _ at ha
    change w u 1 = _ at hb
    rw [ha,hb]
    linarith only [sq_nonneg (w u 2),sq_nonneg (y B δ e d u 2)]
  have h₂ := (r.cone_compare hd le_rfl (hx.2.trans hv) hx.1 (k := 2)
    (by constructor <;> norm_num) w (ref_deriv B v δ e d)).trans
      (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  change ‖w x‖^2 ≤ _
  unfold mixedEnergy at hc h₂
  linarith only [hc,h₂]

theorem Regime.ref_bound (r : Regime B e) (hB : Coupled B) (hδ : 0 < δ) (hd : |d| ≤ 1/4)
    (hv : v ≤ 0.64) (hx : x ∈ Icc u v) :
    ‖reference B v δ e d x‖ ≤ 2 * δ * L B * Real.exp (-0.004/e) := by
  have hL := L_pos B
  calc
    _ ≤ 2 * ‖y B δ e d u‖ * Real.exp (0.9 * (x-u)/e) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
      apply (r.ref_bound_sq hB δ hd hv hx).trans
      gcongr
      norm_num
    _ ≤ 2 * (δ * L B * Real.exp (S d u/e)) * Real.exp (0.9 * (x-u)/e) := by
      gcongr
      exact y_bound _ hδ _ r.pos (by constructor <;> norm_num [u])
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc,mul_assoc _ (Real.exp _),← Real.exp_add,← add_div]
      gcongr
      · exact r.pos.le
      · linarith only [hx.2,hv,S_pre hd (show u ∈ Icc (-1.5:ℝ) u by simp [u]; norm_num),
          show u = 0.55 from rfl]

theorem Regime.ref_small (r : Regime B e) (hB : Coupled B) (hδ : 0 < δ) (hd : |d| ≤ 1/4)
    (hv : v ≤ 0.64) (hx : x ∈ Icc u v) :
    ‖reference B v δ e d x‖ ≤ δ * e := by
  apply (r.ref_bound hB hδ hd hv hx).trans
  linarith only [mul_le_mul_of_nonneg_left r.small hδ.le]

theorem Regime.cancel (r : Regime B e) (hB : Coupled B) (hδ : 0 < δ) (hd : |d| ≤ 1/4)
    (hv : v ≤ 0.64) (hz : D B v e d = 0) :
    amp B v δ e d = 0 ∧ Inside (y B δ e d) δ (-2) v := by
  have ha : amp B v δ e d = 0 := by simp [amp,hz]
  refine ⟨ha,?_⟩
  intro x hx
  rcases le_total x u with hu|hu
  · exact (r.before hδ hd).2 _ ⟨hx.1,hu⟩
  rw [y_split B v δ e d hu,ha,zero_mul,zero_smul,add_zero]
  exact (r.ref_small hB hδ hd hv ⟨hu,hx.2⟩).trans_lt
    (mul_lt_of_lt_one_right hδ (by linarith [r.e_small]))

theorem actual_test (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (hδ : 0 < δ) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 → Actual B v δ e d C ξ ∧
      (D B v e d = 0 → amp B v δ e d = 0 ∧ Inside (y B δ e d) δ (-2) v) := by
  refine ⟨max (colK B) (2*δ*L B),(colK_pos B).trans_le (le_max_left _ _),
    0.004,by norm_num,?_⟩
  filter_upwards [regime B] with e r
  intro d hd
  have hn := (r.den_pos hB hd ⟨(terminal_lt hv).le,hv'⟩).ne'
  have hh := r.before hδ hd
  obtain ⟨h₀,h₁,ha⟩ := ref_u B v δ e d
  refine ⟨⟨evolves_of_continuous (continuous_A B d e).continuousOn e,
    y_start B δ e d,hh.1,hh.2,fun x _ => ⟨y_deriv B δ e d x,elapsed_eq e x,elapsed_deriv e x⟩,
    hn,(den_close hB r.pos hd ⟨(terminal_lt hv).le,hv'⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) r.pos.le),ref_v (terminal_lt hv).le hn δ,
    h₀,h₁,ha,fun x hx => ⟨ref_deriv B v δ e d x,?_⟩⟩,r.cancel hB hδ hd hv'⟩
  exact (r.ref_bound hB hδ hd hv' hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Triple
end ReturnLaws
