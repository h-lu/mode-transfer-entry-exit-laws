module

public import Statement
public import Proofs.Planes
public import Proofs.Comparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


namespace Oscillator

variable {D : Oscillator} {e M a b ν x : ℝ} {Y : ℝ → Planes}

/-- All smallness restrictions here are uniform in the continuous slice and detuning. -/
structure Regime (e M : ℝ) : Prop where
  pos : 0 < e
  bound : 0 < M
  narrow : (2*M+2)*e ≤ 1/8
  early : 10*M*e ≤ 1/2
  decay : Real.exp (-1/(2*e)) ≤ e^2

theorem small_regime (hM : 0 < M) : Small fun e => Regime e M := by
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := (lim.const_mul (2*M+2)).eventually
    (gt_mem_nhds (show (2*M+2)*0 < 1/8 by norm_num))
  have h2 := (lim.const_mul (10*M)).eventually
    (gt_mem_nhds (show (10*M)*0 < 1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1, h2, lim.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/48 by norm_num))] with e he hA hB hC
  change 0 < e at he
  refine ⟨he,hM,hA.le,hB.le,?_⟩
  rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (1/(2*e)) (by positivity) 3
  rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at h
  calc
    1 ≤ (1/(2*e))^3/6 * e^2 := by field_simp; linarith
    _ ≤ _ := by rw [mul_comm (e^2)]; exact mul_le_mul_of_nonneg_right h (sq_nonneg e)

theorem Regime.k (h : Regime e M) : 2*e*M ≤ 1/8 := by linarith [h.narrow,h.pos]
theorem Regime.ele (h : Regime e M) : e ≤ 1/16 := by
  linarith [h.narrow,mul_pos h.pos h.bound]

theorem Energy.total (h : Energy Y e M a b) (he : 0 < e) (hM : 0 < M) (hx : x ∈ Icc a b)
    {r : ℝ} (hr : -1 ≤ r) (hxr : x ≤ r) :
    ∃ p, HasDerivWithinAt (fun t => ‖Y t‖^2) p (Icc a b) x ∧
      e*p ≤ (2*r + 2*e*M)*‖Y x‖^2 := by
  obtain ⟨p,q,hp,hq,hu,hv⟩ := h x hx
  refine ⟨p+q, (hp.fun_add hq).congr (fun t _ => planes_sq _) (planes_sq _),?_⟩
  rw [planes_sq]
  linarith only [(abs_le.mp hu).2, (abs_le.mp hv).2,
    mul_le_mul_of_nonneg_right hr (sq_nonneg ‖Y x 0‖),
    mul_le_mul_of_nonneg_right hxr (sq_nonneg ‖Y x 1‖),
    mul_nonneg (mul_pos he hM).le (sq_nonneg (‖Y x 0‖-‖Y x 1‖))]


theorem Slice.nonzero (h : D.Slice M) (e ν : ℝ) (hx : x ∈ Icc (-3 : ℝ) 4) :
    D.Y e ν x ≠ 0 := by
  intro heq
  have zero : Planes.ODE (D.field e ν) e (-3) 4 (fun _ => 0) := by
    intro y _
    have eq : D.field e ν y 0 = 0 := by apply planes_ext <;> simp [field]
    rw [eq, smul_zero]
    exact hasDerivWithinAt_const _ _ _
  have hu := (h.actual e ν le_rfl le_rfl x hx 0).2.2.2
  have eq := (hu _ heq (h.ode e ν) (show (-3:ℝ) ∈ Icc (-3) 4 by norm_num)).trans
    (hu _ rfl zero (show (-3:ℝ) ∈ Icc (-3) 4 by norm_num)).symm
  rw [h.initial] at eq
  simpa using congrArg (fun w : Planes => w 0) eq

theorem Slice.norm_initial (h : D.Slice M) (e ν : ℝ) : ‖D.Y e ν (-3)‖ = 1 := by
  rw [h.initial]
  have H := planes_sq (pair 1 0)
  simp at H
  exact H.resolve_right (by linarith [norm_nonneg (pair 1 0)])

theorem Slice.energy_full (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    Energy (D.Y e ν) e M (-3) 4 :=
  h.energy r.pos le_rfl le_rfl (h.ode _ _)

theorem Slice.dissipative (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    StrictAntiOn (fun t => ‖D.Y e ν t‖) (Icc (-3 : ℝ) (-1)) := by
  have sub : Icc (-3 : ℝ) (-1) ⊆ Icc (-3) 4 := Icc_subset_Icc_right (by norm_num)
  have H : StrictAntiOn (fun t => ‖D.Y e ν t‖ ^ 2) (Icc (-3 : ℝ) (-1)) := by
    apply strictAnti_of_slope
    intro t ht
    obtain ⟨p,hp,H⟩ := (h.energy_full r ν).total r.pos r.bound (sub ht) le_rfl ht.2
    refine ⟨_, hp.mono sub, neg_of_mul_neg_right ?_ r.pos.le⟩
    exact H.trans_lt (mul_neg_of_neg_of_pos (by linarith [r.k])
      (sq_pos_of_pos (norm_pos_iff.mpr (h.nonzero _ _ (sub ht)))))
  exact fun _ hx _ hy hxy => (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (H hx hy hxy)

theorem Slice.first_piece (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    ‖D.Y e ν (-1)‖^2 ≤ Real.exp (-4/e + 4*M) := by
  have he := r.pos
  let g := fun t : ℝ => (-2/e + 2*M)*t
  have sub : Icc (-3 : ℝ) (-1) ⊆ Icc (-3) 4 := Icc_subset_Icc_right (by norm_num)
  have H : ‖D.Y e ν (-1)‖^2 ≤ ‖D.Y e ν (-3)‖^2 * Real.exp (g (-1) - g (-3)) := by
    apply exp_compare (f := fun t => ‖D.Y e ν t‖^2) (by norm_num)
    intro t ht
    obtain ⟨p,hp,H⟩ := (h.energy_full r ν).total he r.bound (sub ht) le_rfl ht.2
    refine ⟨_,_, hp.mono sub,
      ((hasDerivAt_id' t).const_mul (-2/e+2*M)).hasDerivWithinAt,?_⟩
    apply le_of_mul_le_mul_left _ he
    exact H.trans_eq (by field_simp)
  rwa [h.norm_initial, one_pow, one_mul, show g (-1) - g (-3) = -4/e+4*M by unfold g; ring] at H

/-- Hermitian bound on the second piece up to and including the terminal entrance. -/
theorem Slice.second_piece (h : D.Slice M) (r : Regime e M) (ν : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 2) :
    ‖D.Y e ν x‖^2 ≤ Real.exp (-1/(2*e)) := by
  have he := r.pos
  let g := fun t : ℝ => t^2/e + 2*M*t
  have sub : Icc (-1 : ℝ) x ⊆ Icc (-3) 4 :=
    Icc_subset_Icc (by norm_num) (hx.2.trans (by norm_num))
  have H : ‖D.Y e ν x‖^2 ≤ ‖D.Y e ν (-1)‖^2 * Real.exp (g x - g (-1)) := by
    apply exp_compare (f := fun t => ‖D.Y e ν t‖^2) hx.1
    intro t ht
    obtain ⟨p,hp,H⟩ := (h.energy_full r ν).total he r.bound (sub ht) ht.1 le_rfl
    have d := hasDerivAt_id' t
    refine ⟨_,_, hp.mono sub, (((d.pow 2).div_const e).add (d.const_mul (2*M))).hasDerivWithinAt,?_⟩
    apply le_of_mul_le_mul_left _ he
    exact H.trans_eq (by norm_num; field_simp)
  refine H.trans ((mul_le_mul_of_nonneg_right (h.first_piece r ν) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold g
  have x2 : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
  field_simp
  linarith only [x2, r.early, mul_le_mul_of_nonneg_right hx.2 (mul_pos r.bound he).le]

theorem Slice.before_two (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    Enters (D.Y e ν) (-3) 1 ∧ Inside (D.Y e ν) 1 (-3) 2 := by
  have d := h.dissipative r ν
  refine ⟨⟨h.norm_initial _ _, -1, by norm_num, d⟩, fun x hx => ?_⟩
  rcases le_total x (-1) with h1|h1
  · exact (d (left_mem_Icc.mpr (by norm_num)) ⟨hx.1.le,h1⟩ hx.1).trans_eq (h.norm_initial _ _)
  · have hh := (h.second_piece r ν ⟨h1,hx.2⟩).trans r.decay
    exact (le_of_sq_le_sq hh r.pos.le).trans_lt (by linarith [r.ele])

