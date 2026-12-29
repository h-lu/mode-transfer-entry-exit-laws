module

public import Statement
public import Proofs.ContactReverse
public import Proofs.LeadingRadius
public import Proofs.PowerExample

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Direction, dual pairing and slow modulation with the signed terminal test -/

open Moving Asymptotics
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

def dir (P : Contact d) (e x : ℝ) := ‖P.scaled e x‖⁻¹ • P.scaled e x
def rowDir (P : Contact d) (e x : ℝ) :=
  (P.back e x (P.dir e x))⁻¹ • P.back e x
def reference (P : Contact d) (x : ℝ) := Real.exp (∫ t in P.b..x, P.transport t)

theorem Upper.tame (h : P.Upper) : Tame fun e => ‖P.Z e P.u‖ := by
  apply Tame.log_plus
  simpa only [abs_norm,Upper] using h

theorem Controlled.tame (h : P.Controlled) : Tame fun e => ‖P.scaled e P.u‖ := by
  have hd : Tame fun e => (P.D e)⁻¹ := by
    apply Tame.log
    simpa only [abs_inv,Real.log_inv,mul_neg,neg_zero] using h.2.2.neg
  refine (hd.mul h.1.tame).mono (Eventually.of_forall ?_)
  intro e
  simp only [abs_norm,scaled,norm_smul,Real.norm_eq_abs,abs_mul,abs_abs,le_refl]

theorem scaled_eq (P : Contact d) (he : P.D e ≠ 0) (x : ℝ) :
    P.Z e x = P.D e • P.scaled e x := (smul_inv_smul₀ he _).symm

theorem Z_norm (P : Contact d) (he : P.D e ≠ 0) (x : ℝ) :
    ‖P.Z e x‖ = |P.D e| * ‖P.scaled e x‖ := by
  rw [P.scaled_eq he,norm_smul,Real.norm_eq_abs]

theorem Y_eq (P : Contact d) (e x : ℝ) :
    P.Y e x = Real.exp (P.S x / e) • P.Z e x := by
  rw [Z,smul_smul,← Real.exp_add,neg_div,add_neg_cancel,Real.exp_zero,one_smul]

theorem Y_norm (P : Contact d) (e x : ℝ) :
    ‖P.Y e x‖ = Real.exp (P.S x/e)*‖P.Z e x‖ := by
  rw [P.Y_eq e x,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem unit_eq (P : Contact d) (he : P.D e ≠ 0) (x : ℝ) :
    P.unit e x = sgn (P.D e) • P.dir e x := by
  have h₁ := (abs_pos.mpr he).ne'
  have hs := sgn_mul_abs (P.D e)
  rw [unit,P.Y_norm,P.Y_eq,P.Z_norm he,P.scaled_eq he,dir]
  simp only [smul_smul]
  congr 1
  calc
    _ = |P.D e|⁻¹ * ‖P.scaled e x‖⁻¹ * P.D e := by field_simp
    _ = _ := by
      conv_lhs => rhs; rw [← hs]
      field_simp

theorem dual_eq (P : Contact d) (he : P.D e ≠ 0) (x : ℝ) :
    P.dual e x = sgn (P.D e) • P.rowDir e x := by
  have hi : (sgn (P.D e))⁻¹ = sgn (P.D e) := by
    rcases lt_or_gt_of_ne he with h|h
    · simp [sgn,Real.sign_of_neg h]
    · simp [sgn,Real.sign_of_pos h]
  rw [dual,P.unit_eq he,map_smul,smul_eq_mul,mul_inv,hi,rowDir,smul_smul]

theorem modulation_eq (P : Contact d) (he : P.D e ≠ 0) (x : ℝ) :
    P.modulation e x = ‖P.scaled e x‖ / ‖P.scaled e P.b‖ := by
  rw [modulation,P.Z_norm he,P.Z_norm he,mul_div_mul_left _ _ (abs_pos.mpr he).ne']


namespace Regular
variable (h : P.Regular n)
include h

theorem V_norm (hx : x ∈ Icc P.u P.v) : ‖P.frame.V x‖ = P.lift x := by
  change ‖P.lift x • P.r x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (P.lift_pos _),(h.data hx).2.1.2,mul_one]

theorem pairing (hx : x ∈ Icc P.u P.v) : P.frame.L x (P.r x) = (P.lift x)⁻¹ := by
  simp only [frame,smul_apply,(h.data hx).2.1.1.2.2,smul_eq_mul,mul_one]

theorem ratio (hx : x ∈ Icc P.u P.v) :
    P.lift x / P.lift P.b = P.reference x := by
  have hr := intervalIntegral.integral_add_adjacent_intervals
    (h.transport_integrable (right_mem_Icc.mpr h.uv.le) h.center)
    (h.transport_integrable h.center hx)
  rw [lift,lift,reference,← hr,Real.exp_add,mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

theorem scaled_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.scaled P.frame.V x := by
  apply h.forward.close h.scaled_flow (hc.2.1.mono fun _ he => P.fixed_end he)
    _ (P.frame.tame_perp hc.tame) hx
  exact Eventually.of_forall fun _ => ⟨norm_nonneg _,.inl ⟨rfl,le_rfl⟩⟩

theorem norm_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j (fun e y => ‖P.scaled e y‖) P.lift x := by
  have hv := (P.lift_pos x).trans_eq (h.V_norm (Ioo_subset_Icc_self hx)).symm
  refine ((h.scaled_close hc hx j).map (H := fun v => ‖v‖)
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp hv))).congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)] with y hy
  exact h.V_norm hy

theorem dir_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.dir P.r x := by
  have hn := (h.norm_close hc hx j).map (H := fun x => x⁻¹)
    (contDiffAt_id.inv (P.lift_pos _).ne')
  refine (hn.smul (h.scaled_close hc hx j)).congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards with y
  exact inv_smul_smul₀ (P.lift_pos y).ne' (P.r y)

theorem dual_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.rowDir P.l x := by
  have hb := h.back_close hx j
  have hp := hb.clm (h.dir_close hc hx j)
  have hv : P.frame.L x (P.r x) ≠ 0 := by
    rw [h.pairing (Ioo_subset_Icc_self hx)]
    exact inv_ne_zero (P.lift_pos _).ne'
  have hn := hp.map (H := fun x => x⁻¹) (contDiffAt_id.inv hv)
  refine (hn.smul hb).congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)] with y hy
  rw [h.pairing hy,inv_inv]
  exact smul_inv_smul₀ (P.lift_pos _).ne' _

theorem modulation_close (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.modulation P.reference x := by
  have hn := h.norm_close hc hx j
  have hb := (h.norm_close hc h.span j).freeze x
  have hm := (hn.pair hb).map (H := fun z => z.1 / z.2)
    (contDiffAt_fst.div contDiffAt_snd (P.lift_pos _).ne')
  refine hm.congr ?_ ?_
  · exact Eventually.prod_inl hc.2.1 (𝓝 x) |>.mono fun z hz => (P.modulation_eq hz z.2).symm
  · filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)] with y hy
    exact h.ratio hy


theorem positive (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) :
    ∀ᶠ z in tube x, 0 < ‖P.scaled z.1 z.2‖ ∧ 0 < ‖P.Y z.1 z.2‖ ∧
      P.back z.1 z.2 (P.unit z.1 z.2) ≠ 0 ∧ P.dual z.1 z.2 (P.unit z.1 z.2) = 1 := by
  have ht := ((h.back_close hx 0).clm (h.dir_close hc hx 0)).limit
  have hp : 0 < P.frame.L x (P.r x) := by
    rw [h.pairing (Ioo_subset_Icc_self hx)]
    exact inv_pos.mpr (P.lift_pos _)
  filter_upwards [ht.eventually (lt_mem_nhds hp),
    (h.norm_close hc hx 0).limit.eventually (lt_mem_nhds (P.lift_pos x)),
    Eventually.prod_inl hc.2.1 (𝓝 x)] with z hz h₁ he
  have h₂ : P.back z.1 z.2 (P.unit z.1 z.2) ≠ 0 := by
    rw [P.unit_eq he,map_smul,smul_eq_mul]
    exact mul_ne_zero (abs_pos.mp (by rw [sgn_abs he]; norm_num)) hz.ne'
  refine ⟨h₁,?_,h₂,?_⟩
  · rw [P.Y_norm,P.Z_norm he]
    exact mul_pos (Real.exp_pos _) (mul_pos (abs_pos.mpr he) h₁)
  · rw [dual,smul_apply,smul_eq_mul,inv_mul_cancel₀ h₂]

theorem directions (hc : P.Controlled) (ha : a ∈ Ioo P.u P.b)
    (hb : b ∈ Ioo P.b P.v) (j : ℕ) :
    ∃ C > 0, Small fun e => P.Directions j a b C e := by
  have hab := ha.2.trans hb.1
  have hs : Icc a b ⊆ Ioo P.u P.v := Icc_subset_Ioo ha.1 hb.2
  obtain ⟨A,hA,h₁⟩ := jet_uniform hab (fun _ hy => h.dir_close hc (hs hy) j)
  obtain ⟨B,_,h₂⟩ := jet_uniform hab (fun _ hy => h.dual_close hc (hs hy) j)
  obtain ⟨C,_,h₃⟩ := jet_uniform hab (fun _ hy => h.modulation_close hc (hs hy) j)
  have hp := compact_tube (s := Icc a b) isCompact_Icc
    (P := fun e x => 0 < ‖P.scaled e x‖ ∧ 0 < ‖P.Y e x‖ ∧
      P.back e x (P.unit e x) ≠ 0 ∧ P.dual e x (P.unit e x) = 1)
    (fun _ hx => h.positive hc (hs hx))
  let K := max A (max B C)
  have hA' : A ≤ K := le_max_left _ _
  have hB' : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hA.trans_le hA',?_⟩
  filter_upwards [hc.2.1,hp,h₁,h₂,h₃,ScaleLimit.pos] with e he h₀ hr hl hm he'
  refine ⟨fun _ hx => (h₀ _ hx).2,?_,?_,hm.mono (mul_le_mul_of_nonneg_right hC' he'.le)⟩
  · simpa only [smul_sub,unit_eq P he] using!
      (hr.signed hab (sgn_abs he)).mono (mul_le_mul_of_nonneg_right hA' he'.le)
  · simpa only [smul_sub,dual_eq P he] using!
      (hl.signed hab (sgn_abs he)).mono (mul_le_mul_of_nonneg_right hB' he'.le)

end Regular
end Contact
end ReturnLaws
