module

public import Statement
public import Proofs.PlaneEstimates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Forward and backward inequalities on the last interval

Write U and V for the squared coordinate norms. For k = 2εM the quantities
U − k²V and V − k²U are respectively nonincreasing and nondecreasing.
The difference V − U is also nondecreasing. These comparisons avoid any
lower bound on a transmitted scalar, including in the mixed boundary problem.
-/

namespace Oscillator
variable {D : Oscillator} {e M ν x : ℝ} {Y : ℝ → Planes}

private theorem barriers {p q u v k : ℝ} (he : 0 < e) (hx : 2 ≤ x)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : |e*p + 2*u^2| ≤ k*u*v) (hq : |e*q - 2*x*v^2| ≤ k*u*v) :
    p - k^2*q ≤ 0 ∧ 0 ≤ q - k^2*p ∧ 0 ≤ q-p := by
  have h1 := (abs_le.mp hp).2
  have h2 : 4*v^2 - k*u*v ≤ e*q := by
    linarith only [(abs_le.mp hq).1, mul_le_mul_of_nonneg_right hx (sq_nonneg v)]
  have k2 : k^2 ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
  have h5 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ k*u*v by positivity)
  refine ⟨nonpos_of_mul_nonpos_right ?_ he, nonneg_of_mul_nonneg_right ?_ he,
    nonneg_of_mul_nonneg_right ?_ he⟩
  · linarith only [h1,h3,h5,sq_nonneg (u-k*v),sq_nonneg u,sq_nonneg (k*v)]
  · linarith only [h2,h4,h5,sq_nonneg (k*u-v),sq_nonneg (k*u),sq_nonneg v]
  · linarith only [h1,h2,mul_le_mul_of_nonneg_right hk1 (mul_nonneg hu hv),
      sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]

theorem Energy.cones (h : Energy Y e M 2 4) (r : Regime e M) :
    let k := 2*e*M
    AntitoneOn (fun t => ‖Y t 0‖^2 - k^2 * ‖Y t 1‖^2) (Icc (2:ℝ) 4) ∧
    MonotoneOn (fun t => ‖Y t 1‖^2 - k^2 * ‖Y t 0‖^2) (Icc (2:ℝ) 4) ∧
    MonotoneOn (fun t => ‖Y t 1‖^2 - ‖Y t 0‖^2) (Icc (2:ℝ) 4) := by
  intro k
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) r.pos.le) r.bound.le
  have hk1 : k ≤ 1 := r.k.trans (by norm_num)
  refine ⟨anti_of_slope ?_, mono_of_slope ?_, mono_of_slope ?_⟩ <;>
    intro t ht <;>
    obtain ⟨p,q,hp,hq,hu,hv⟩ := h t ht <;>
    have H := barriers r.pos ht.1 hk hk1 (norm_nonneg _) (norm_nonneg _) hu hv
  · exact ⟨_,hp.fun_sub (hq.const_mul (k^2)),H.1⟩
  · exact ⟨_,hq.fun_sub (hp.const_mul (k^2)),H.2.1⟩
  · exact ⟨_,hq.fun_sub hp,H.2.2⟩

theorem Energy.from_left (h : Energy Y e M 2 4) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4) :
    ‖Y x 0‖^2 ≤ (2*e*M)^2*‖Y x 1‖^2 + ‖Y 2 0‖^2 := by
  have H := (h.cones r).1 (left_mem_Icc.mpr (by norm_num)) hx hx.1
  linarith only [H,mul_nonneg (sq_nonneg (2*e*M)) (sq_nonneg ‖Y 2 1‖)]

theorem Energy.from_right (h : Energy Y e M 2 4) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4) :
    ‖Y x 1‖^2 ≤ (2*e*M)^2*‖Y x 0‖^2 + ‖Y 4 1‖^2 := by
  have H := (h.cones r).2.1 hx (right_mem_Icc.mpr (by norm_num)) hx.2
  linarith only [H,mul_nonneg (sq_nonneg (2*e*M)) (sq_nonneg ‖Y 4 0‖)]

theorem Energy.mixed_bound (h : Energy Y e M 2 4) (r : Regime e M) (h4 : Y 4 1 = 0)
    (hx : x ∈ Icc (2:ℝ) 4) : ‖Y x‖^2 ≤ 2 * ‖Y 2 0‖^2 := by
  have hl := h.from_left r hx
  have hr := h.from_right r hx
  rw [h4, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hr
  have h0 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) r.pos.le) r.bound.le
  have hk : (2*e*M)^2 ≤ 1/2 := by nlinarith only [h0,r.k]
  rw [planes_sq]
  linarith only [hl,hr,mul_le_mul_of_nonneg_right hk (sq_nonneg ‖Y x 0‖),
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖Y x 1‖)]


theorem Slice.terminal_energy (h : D.Slice M) (r : Regime e M)
    (hy : Planes.ODE (D.field e ν) e 2 4 Y) : Energy Y e M 2 4 :=
  h.energy r.pos (by norm_num) le_rfl hy

theorem Slice.terminal_ode (h : D.Slice M) (e ν : ℝ) :
    Planes.ODE (D.field e ν) e 2 4 (D.Y e ν) :=
  (h.ode _ _).subinterval (by norm_num) le_rfl

theorem diff_ode {Z : ℝ → Planes}
    (hy : Planes.ODE (D.field e ν) e 2 4 Y) (hz : Planes.ODE (D.field e ν) e 2 4 Z) :
    Planes.ODE (D.field e ν) e 2 4 (fun t => Y t - Z t) := by
  simpa using sub_solution 1 hy hz

theorem Slice.mixed_unique (h : D.Slice M) (r : Regime e M) {W Z : ℝ → Planes}
    (hw : D.Mixed e ν W) (hz : D.Mixed e ν Z) : EqOn W Z (Icc 2 4) := by
  have hE := h.terminal_energy r (diff_ode hw.1 hz.1)
  intro x hx
  have h4 : (W 4 - Z 4) 1 = 0 := by simp [hw.2.2,hz.2.2]
  have hh := hE.mixed_bound r h4 hx
  have h2 : (W 2 - Z 2) 0 = 0 := by simp [hw.2.1,hz.2.1]
  rw [h2,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (W x-Z x)]))

theorem Slice.mixed_exists (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    ∃ Z, D.Mixed e ν Z := by
  let W := Planes.flow (D.field e ν) e 2 (pair 0 1)
  obtain ⟨hw,ho,_⟩ := h.actual e ν (a := 2) (b := 4) (by norm_num)
    le_rfl 2 (by norm_num) (pair 0 1)
  change W 2 = pair 0 1 at hw
  have wn : W 4 1 ≠ 0 := by
    intro eq
    have H := (h.terminal_energy r ho).mixed_bound r eq (left_mem_Icc.mpr (by norm_num))
    change ‖W 2‖^2 ≤ 2*‖W 2 0‖^2 at H
    rw [hw,planes_sq] at H
    norm_num at H
  let c := D.Y e ν 4 1 / W 4 1
  refine ⟨fun t => D.Y e ν t - c • W t, sub_solution c (h.terminal_ode e ν) ho, ?_, ?_⟩
  · simp [hw]
  · simp [c,div_mul_cancel₀ _ wn]

theorem Slice.mixed (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    ∃ Z, D.Mixed e ν Z ∧ (∀ W, D.Mixed e ν W → EqOn W Z (Icc 2 4)) ∧
    ∀ x ∈ Icc (2 : ℝ) 4, ‖Z x‖ ≤ 2*Real.exp (-(1/4)/e) ∧
      D.Y e ν x - Z x =
        Planes.flow (D.field e ν) e 2 (pair 0 (D.Y e ν 2 1 - Z 2 1)) x := by
  obtain ⟨Z,hz⟩ := h.mixed_exists r ν
  refine ⟨Z,hz, fun _ hw => h.mixed_unique r hw hz,fun x hx => ⟨?_,?_⟩⟩
  · have H := (h.terminal_energy r hz.1).mixed_bound r hz.2.2 hx
    rw [hz.2.1] at H
    have y := h.second_piece r ν (right_mem_Icc.mpr (by norm_num))
    rw [planes_sq] at y
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← Real.exp_nat_mul, show (↑(2:ℕ):ℝ) * (-(1/4)/e) = -1/(2*e) by push_cast; ring]
    linarith only [H,y,sq_nonneg ‖D.Y e ν 2 1‖,Real.exp_pos (-1/(2*e))]
  · have init : D.Y e ν 2 - Z 2 = pair 0 (D.Y e ν 2 1 - Z 2 1) := by
      apply planes_ext <;> simp [hz.2.1]
    exact (h.actual e ν (a := 2) (b := 4) (by norm_num) le_rfl 2 (by norm_num) _).2.2.2
      _ init (diff_ode (h.terminal_ode e ν) hz.1) hx


/-- A unit crossing traps the rest of the trajectory in the expanding cone. -/
theorem Slice.after_unit (h : D.Slice M) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4)
    (hu : ‖D.Y e ν x‖ = 1) {t : ℝ} (ht : t ∈ Icc x 4) :
    1/2 ≤ ‖D.Y e ν t 1‖^2 ∧ ‖D.Y e ν t 0‖ ≤ (2*M+2)*e * ‖D.Y e ν t 1‖ := by
  let y := D.Y e ν
  have he := r.pos
  have hm := r.bound
  have h2 : ‖y 2 0‖^2 ≤ e^2 := by
    have H := (h.second_piece r ν (right_mem_Icc.mpr (by norm_num))).trans r.decay
    rw [planes_sq] at H
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) H
  have hE : Energy y e M 2 4 := h.terminal_energy r (h.terminal_ode e ν)
  have ht' : t ∈ Icc (2:ℝ) 4 := ⟨hx.1.trans ht.1,ht.2⟩
  have big : 1/2 ≤ ‖y t 1‖^2 := by
    have H := (hE.cones r).2.2 hx ht' ht.1
    have n : ‖y x 0‖^2 + ‖y x 1‖^2 = 1 := (planes_sq _).symm.trans (by rw [show ‖y x‖ = 1 from hu,one_pow])
    have k2 : (2*e*M)^2 ≤ 1/8 := by
      nlinarith only [r.k, (show 0 < 2*e*M by positivity)]
    have ep : e^2 ≤ 1/16 := by nlinarith only [r.ele,he]
    linarith only [H,h2,n,hE.from_left r hx,
      mul_le_mul_of_nonneg_right k2 (sq_nonneg ‖y x 1‖),ep,
      sq_nonneg ‖y x 0‖,sq_nonneg ‖y t 0‖]
  refine ⟨big, le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    _ ≤ (2*e*M)^2 * ‖y t 1‖^2 + ‖y 2 0‖^2 := hE.from_left r ht'
    _ ≤ (2*e*M)^2 * ‖y t 1‖^2 + e^2 := by gcongr
    _ ≤ ((2*M+2)*e * ‖y t 1‖)^2 := by
      linarith only [mul_le_mul_of_nonneg_left big (sq_nonneg e),sq_nonneg e,
        mul_nonneg (mul_nonneg hm.le (sq_nonneg e)) (sq_nonneg ‖y t 1‖)]

private theorem outward_slope {u v p q t : ℝ} (r : Regime e M) (ht : 2 ≤ t)
    (hu : 0 ≤ u) (hb : 1/2 ≤ v^2) (hv : 0 ≤ v) (h : u ≤ (2*M+2)*e*v)
    (hp : |e*p + 2*u^2| ≤ 2*e*M*u*v) (hq : |e*q - 2*t*v^2| ≤ 2*e*M*u*v) :
    0 < p + q := by
  have huv : u ≤ v := h.trans ((mul_le_mul_of_nonneg_right r.narrow hv).trans (by linarith))
  have cb := mul_le_mul_of_nonneg_right r.k (mul_nonneg hu hv)
  refine pos_of_mul_pos_right ?_ r.pos.le
  linarith only [(abs_le.mp hp).1, (abs_le.mp hq).1, hb, cb,
    mul_le_mul_of_nonneg_right ht (sq_nonneg v), pow_le_pow_left₀ hu huv 2,
    mul_le_mul_of_nonneg_right huv hv]

theorem Slice.rising (h : D.Slice M) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4)
    (hu : ‖D.Y e ν x‖ = 1) {t : ℝ} (ht : t ∈ Icc x 4) :
    ∃ p, HasDerivWithinAt (fun y => ‖D.Y e ν y‖^2) p (Icc (-3) 4) t ∧ 0 < p := by
  have ht2 := hx.1.trans ht.1
  obtain ⟨p,q,hp,hq,ha,hb⟩ := h.energy_full r ν t ⟨by linarith,ht.2⟩
  obtain ⟨big,small⟩ := h.after_unit r hx hu ht
  exact ⟨_,(hp.fun_add hq).congr (fun _ _ => planes_sq _) (planes_sq _),
    outward_slope r ht2 (norm_nonneg _) big (norm_nonneg _) small ha hb⟩

theorem Slice.transverse (h : D.Slice M) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4)
    (hu : ‖D.Y e ν x‖ = 1) : D.Transverse e ν x := by
  obtain ⟨p,hp,hp0⟩ := h.rising r hx hu (left_mem_Icc.mpr hx.2)
  have hh := hp.sqrt (by simp [hu])
  simp only [Real.sqrt_sq (norm_nonneg _),hu] at hh
  unfold Transverse
  have hx' : x ∈ Icc (-3:ℝ) 4 := ⟨by linarith [hx.1],hx.2⟩
  rw [hh.derivWithin (uniqueDiffOn_Icc (by norm_num) x hx')]
  positivity

theorem Slice.end_ge (h : D.Slice M) (r : Regime e M) (hx : x ∈ Icc (2:ℝ) 4)
    (hu : ‖D.Y e ν x‖ = 1) : 1 ≤ ‖D.Y e ν 4‖ := by
  have mono : MonotoneOn (fun t => ‖D.Y e ν t‖^2) (Icc x 4) := by
    apply mono_of_slope
    intro t ht
    obtain ⟨p,hp,hp0⟩ := h.rising r hx hu ht
    exact ⟨_, hp.mono (Icc_subset_Icc_left (by linarith [hx.1])),hp0.le⟩
  have H := mono (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2
  simp only [hu] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

end Oscillator
end ReturnLaws

