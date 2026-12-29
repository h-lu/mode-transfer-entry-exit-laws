module

public import Statement
public import Proofs.TripleMixed
public import Proofs.LeadingRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Power lower bounds and transversality of the first physical hit -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

theorem Regime.positive_energy (r : Regime B e) (hd : |d| ≤ 1/4) (hx : u ≤ x)
    (w : Vec 3) (h : 0 < ‖w‖) (ht : 0.8 * ‖w‖ ≤ |w 2|) :
    0 < energy B d e x w := by
  have hl : -(‖B‖ * ‖w‖^2) ≤ ⟪w, B w⟫ := by
    have hi := (abs_real_inner_le_norm w (B w)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg _))
    linarith only [(abs_le.mp hi).1]
  have hf : -0.001 * ‖w‖^2 ≤ e * ⟪w,B w⟫ := by
    linarith only [mul_le_mul_of_nonneg_left hl r.pos.le,
      mul_le_mul_of_nonneg_right r.weak (sq_nonneg ‖w‖)]
  have h₁ := mul_nonneg (show 0 ≤ x+d by
    linarith [show (0.55:ℝ) ≤ x from hx,(abs_le.mp hd).1]) (sq_nonneg (w 1))
  have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ 2*x+1 by
    linarith [show (0.55:ℝ) ≤ x from hx]) (sq_nonneg (w 2))
  have h₃ := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at h₃
  rw [energy_eq]
  linarith only [hf,h₁,h₂,h₃,sq_three w,sq_nonneg (w 1),sq_pos_of_pos h]

theorem Regime.crossing (r : Regime B e) (hδ : 0 < δ) (hd : |d| ≤ 1/4) (hx : u ≤ x)
    (hn : ‖y B δ e d x‖ = δ) {a : ℝ} (ha : a ≠ 0)
    (hs : ‖δ⁻¹ • y B δ e d x - sgn a • output‖ ≤ 6 * (colK B * e)) :
    Outward (y B δ e d) x := by
  have hh := (coord_abs _ 2).trans hs
  rw [PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,out₂,smul_eq_mul,smul_eq_mul,mul_one] at hh
  have hh' := (abs_abs_sub_abs_le_abs_sub _ _).trans hh
  rw [sgn_abs ha,abs_mul,abs_inv,abs_of_pos hδ] at hh'
  have ht : 0.8 * ‖y B δ e d x‖ ≤ |y B δ e d x 2| := by
    rw [hn,mul_comm,← le_inv_mul_iff₀ hδ]
    linarith only [(abs_le.mp hh').1,r.narrow]
  have hp := r.positive_energy hd hx _ (hδ.trans_eq hn.symm) ht
  have h := (y_deriv B δ e d x).norm_sq.sqrt (by simp [hn,hδ.ne'])
  simp only [Real.sqrt_sq (norm_nonneg _),hn,real_inner_smul_right] at h
  unfold energy at hp
  unfold Outward
  rw [h.deriv]
  have := r.pos
  positivity

def Observed (B : Op 3) (v δ e d x : ℝ) :=
  x ∈ Ioc u v ∧ First (y B δ e d) δ (-2) x ∧ Outward (y B δ e d) x ∧
  |S d x + e*Real.log (|D B v e d|)| ≤ 10 * colK B * e^2 ∧
  ‖δ⁻¹ • y B δ e d x - sgn (D B v e d) • output‖ ≤ 6 * (colK B * e)

theorem Regime.at_hit (r : Regime B e) (hB : Coupled B) (hv : v ≤ 0.64)
    (hδ : 0 < δ) (hd : |d| ≤ 1/4) (hD : D B v e d ≠ 0)
    (hx : x ∈ Ioc u v) (hh : First (y B δ e d) δ (-2) x) :
    Observed B v δ e d x := by
  have hu : u ≤ x := hx.1.le
  have hb := r.den_pos hB hd ⟨hu.trans hx.2,hv⟩
  let a := D B v e d * (Real.exp (S d x/e) / den B v e d)
  have hw : ‖δ⁻¹ • y B δ e d x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ,hh.2.2.1,inv_mul_cancel₀ hδ.ne']
  have hz : ‖δ⁻¹ • reference B v δ e d x‖ ≤ colK B * e := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
    exact le_trans ((inv_mul_le_iff₀ hδ).mpr (r.ref_small hB hδ hd hv ⟨hu,hx.2⟩)) r.e_le
  have h : δ⁻¹ • y B δ e d x =
      δ⁻¹ • reference B v δ e d x + a • column B e d x := by
    rw [y_split B v δ e d hu,smul_add,smul_smul,amp]
    congr 2
    unfold a
    field_simp
  obtain ⟨h₀,h₁,hs⟩ := unit_approx hw output_norm (by linarith [r.narrow]) hz
    (column_close hB r.pos hd ⟨hu,hx.2.trans hv⟩) h
  have he := leading_log r.pos hb (by linarith [r.narrow] : colK B * e ≤ 1/10)
    (den_close hB r.pos hd ⟨hu.trans hx.2,hv⟩) h₀ h₁
  rw [show sgn a = sgn (D B v e d) from sgn_pos_factor (div_pos (Real.exp_pos _) hb)] at hs
  exact ⟨hx,hh,r.crossing hδ hd hu hh.2.2.1 hD hs,he.trans_eq (by ring),hs⟩

theorem Regime.hit (r : Regime B e) (hB : Coupled B) (hv : v ∈ Icc u (0.64 : ℝ))
    (hδ : 0 < δ) (hd : |d| ≤ 1/4) (hD : 1 ≤ Real.exp (S d v/e) * |D B v e d|) :
    ∃ x, Observed B v δ e d x := by
  have hn : δ ≤ ‖y B δ e d v‖ := by
    apply le_trans _ (coord_abs _ 2)
    rw [y_final,abs_mul,abs_mul,abs_of_pos hδ,abs_of_pos (Real.exp_pos _),mul_assoc]
    exact le_mul_of_one_le_right hδ.le hD
  obtain ⟨ha,hi⟩ := r.before hδ hd
  obtain ⟨x,hx,hh⟩ := first_of_end_ge (by norm_num [u]) hv.1 ha hi
    (y_cont _ _ _ _).continuousOn hn
  have hne : D B v e d ≠ 0 := by
    intro h
    norm_num [h] at hD
  exact ⟨x,r.at_hit hB hv.2 hδ hd hne hx hh⟩

theorem u_b : u < b 0 := by
  linarith [(b_bounds (by norm_num : |(0:ℝ)| ≤ 1/4)).1,show u = 0.55 from rfl]

theorem zero_identity : b 0 ^ 2 + b 0 - 1 = 0 := by
  have h := S_b (by norm_num : |(0:ℝ)| ≤ 1/4)
  rw [S_terminal (by norm_num) u_b.le] at h
  simpa using h

theorem terminal_growth (hv : b 0 < v) : 0 < v^2+v-1 := by
  have hb : 0 < b 0 := lt_trans (by norm_num [u]) u_b
  linarith only [zero_identity,hv,pow_le_pow_left₀ hb.le hv.le 2]

theorem power_growth (B : Op 3) (hv : b 0 < v) (M C : ℝ) :
    Small fun e => ∀ d, |d| ≤ 1/4 → e^M ≤ |D B v e d| →
      C ≤ Real.exp (S d v/e) * |D B v e d| := by
  filter_upwards [ScaleLimit.grows (terminal_growth hv) C M,ScaleLimit.pos] with e hh he
  intro d hd hD
  apply hh.le.trans
  rw [S_terminal hd (terminal_lt hv).le]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) he.le)) hD
      (Real.rpow_nonneg he.le _) (Real.exp_pos _).le

theorem power_test (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (hδ : 0 < δ)
    (M : ℝ) :
    ∃ C > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 → e^M ≤ |D B v e d| →
      ∃ x ∈ Ioc u v, First (y B δ e d) δ (-2) x ∧ Outward (y B δ e d) x ∧
        |S d x + e*Real.log (|D B v e d|)| ≤ C*e^2 ∧ elapsed e x = (x+2)/e ∧
        ‖δ⁻¹ • y B δ e d x - sgn (D B v e d) • output‖ ≤ C*e := by
  refine ⟨10 * colK B,mul_pos (by norm_num) (colK_pos _),?_⟩
  filter_upwards [regime B,power_growth B hv M 1] with e r hg
  intro d hd hD
  obtain ⟨x,hx,hf,ho,ha,hs⟩ := r.hit hB ⟨(terminal_lt hv).le,hv'⟩ hδ hd (hg d hd hD)
  exact ⟨x,hx,hf,ho,ha,elapsed_eq e x,hs.trans
    (by linarith only [mul_pos (colK_pos B) r.pos])⟩

end Triple
end ReturnLaws
