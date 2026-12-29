module

public import Statement
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Coordinates and the physical oscillator IVP -/

@[simp] theorem pair_fst (z w : ℂ) : pair z w 0 = z := by simp [pair]
@[simp] theorem pair_snd (z w : ℂ) : pair z w 1 = w := by simp [pair]

theorem planes_ext {y v : Planes} (h : y 0 = v 0) (k : y 1 = v 1) : y = v := by
  ext i : 1
  fin_cases i
  · exact h
  · exact k

@[simp] theorem pair_eta (v : Planes) : pair (v 0) (v 1) = v :=
  planes_ext (by simp) (by simp)

theorem planes_sq (v : Planes) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem planes_coord {Y : ℝ → Planes} {s : Set ℝ} {x : ℝ} {w : Planes}
    (h : HasDerivWithinAt Y w s x) (i : Fin 2) :
    HasDerivWithinAt (fun t => Y t i) (w i) s x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp_hasDerivWithinAt x h

theorem continuousOn_pair {f g : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun t => pair (f t) (g t)) s := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i = 0
  · simpa [hi] using hf
  · simpa [hi] using hg

namespace Planes

variable {A : Field} {e a b : ℝ} {Y : ℝ → Planes}

theorem ODE.cont (h : ODE A e a b Y) : ContinuousOn Y (Icc a b) :=
  fun x hx => (h x hx).continuousWithinAt

theorem ODE.subinterval {s t : ℝ} (h : ODE A e a b Y) (ha : a ≤ s) (hb : t ≤ b) :
    ODE A e s t Y := by
  intro x hx
  exact (h x (Icc_subset_Icc ha hb hx)).mono (Icc_subset_Icc ha hb)


end Planes

namespace Oscillator

open Complex

variable {D : Oscillator} {e ν M a b : ℝ}

theorem field_add (D : Oscillator) (e ν x : ℝ) (y w : Planes) :
    D.field e ν x (y+w) = D.field e ν x y + D.field e ν x w := by
  apply planes_ext <;> simp [field] <;> ring

theorem field_smul (D : Oscillator) (e ν x : ℝ) (r : ℂ) (y : Planes) :
    D.field e ν x (r • y) = r • D.field e ν x y := by
  apply planes_ext <;> simp [field] <;> ring

theorem field_real_smul (D : Oscillator) (e ν x r : ℝ) (y : Planes) :
    D.field e ν x (r • y) = r • D.field e ν x y := by
  apply planes_ext <;> simp [field, Complex.real_smul] <;> ring

theorem Slice.coord (h : D.Slice M) :
    ContinuousOn (fun x : ℝ => D.B (x+1)) (Icc (-3) 4) ∧
    ContinuousOn (fun x : ℝ => D.C (x+1)) (Icc (-3) 4) := by
  have m : MapsTo (fun x : ℝ => x+1) (Icc (-3) 4) (Icc (-2) 5) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have c : ContinuousOn (fun x : ℝ => x+1) (Icc (-3) 4) := by fun_prop
  simpa only [Function.comp_def, ofReal_add, ofReal_one] using
    And.intro (h.1.comp c m) (h.2.1.comp c m)

theorem Slice.bound (h : D.Slice M) {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 4) :
    ‖D.B (x+1)‖ ≤ M ∧ ‖D.C (x+1)‖ ≤ M := by
  simpa only [ofReal_add, ofReal_one] using h.2.2 (x+1) (by constructor <;> linarith [hx.1,hx.2])

theorem Slice.actual (h : D.Slice M) (e ν : ℝ)
    (ha : -3 ≤ a) (hb : b ≤ 4) : Planes.Actual (D.field e ν) e a b := by
  refine Planes.actual_of_linear e (fun y => ?_) (D.field_add e ν) (D.field_real_smul e ν)
  apply ContinuousOn.mono _ (Icc_subset_Icc ha hb)
  have ⟨hB,hC⟩ := h.coord
  unfold field
  apply continuousOn_pair <;> fun_prop

theorem Slice.initial (h : D.Slice M) (e ν : ℝ) :
    D.Y e ν (-3) = pair 1 0 := by
  exact (h.actual e ν le_rfl le_rfl (-3) (by norm_num) _).1

theorem Slice.ode (h : D.Slice M) (e ν : ℝ) :
    Planes.ODE (D.field e ν) e (-3) 4 (D.Y e ν) :=
  (h.actual e ν le_rfl le_rfl (-3) (by norm_num) _).2.1


/-- Subtracting a complex multiple of a solution works for this field. -/
theorem sub_solution {Y Z : ℝ → Planes} (r : ℂ)
    (hy : Planes.ODE (D.field e ν) e a b Y) (hz : Planes.ODE (D.field e ν) e a b Z) :
    Planes.ODE (D.field e ν) e a b (fun t => Y t - r • Z t) := by
  intro x hx
  have eq : D.field e ν x (Y x - r • Z x) =
      D.field e ν x (Y x) - r • D.field e ν x (Z x) := by
    rw [sub_eq_add_neg, ← neg_smul, field_add, field_smul, neg_smul, sub_eq_add_neg]
  rw [eq, smul_sub, smul_comm (1/e) r]
  exact (hy x hx).sub ((hz x hx).const_smul r)

theorem Slice.shiftedODE (h : D.Slice M) (he : 0 < e) (ν : ℝ) : D.ShiftedODE e ν := by
  unfold ShiftedODE
  intro W
  constructor
  · simp [W, shifted, h.initial]
  intro x hx
  let d : ℂ := -1 + I*(1+ν)
  let F := fun t : ℝ => exp (-d*((t : ℂ)+3)/e)
  have df : HasDerivWithinAt F (F x * (-d / e)) (Icc (-3) 4) x := by
    have dx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    simpa only [F, mul_one] using (((dx.add_const 3).const_mul (-d)).div_const (e : ℂ)).cexp.hasDerivWithinAt
  have hne : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he.ne'
  have eq : F x • ((1/e) • D.field e ν x (D.Y e ν x)) + (F x * (-d / e)) • D.Y e ν x =
      pair (D.B (x+1) * W x 1) (z ν x/e * W x 1 + D.C (x+1) * W x 0) := by
    change F x • ((1/e) • D.field e ν x (D.Y e ν x)) + (F x * (-d / e)) • D.Y e ν x =
      pair (D.B (x+1) * (F x • D.Y e ν x) 1)
        (z ν x/e * (F x • D.Y e ν x) 1 + D.C (x+1) * (F x • D.Y e ν x) 0)
    apply planes_ext <;> simp [field, Complex.real_smul, z, d] <;> field_simp <;> ring
  rw [← eq]
  exact df.smul (h.ode e ν x hx)

/-- The exact magnitude of the two normalizations at a real section. -/
theorem scaled_norm (D : Oscillator) {e : ℝ} (he : 0 < e) (ν x : ℝ) (i : Fin 2) :
    ‖D.scaled e ν x i‖ = Real.exp ((5 + ν^2 - x^2)/(2*e)) * ‖D.Y e ν x i‖ := by
  simp only [scaled, shifted, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_exp,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  simp [phase, z, sq, div_re, Complex.normSq_ofReal]
  field_simp
  ring

theorem time_eq (e x : ℝ) : time e x = (x+3)/e := by
  simp [time, intervalIntegral.integral_const]
  ring

theorem diag_re (u z : ℂ) : ⟪u, z * u⟫ = z.re * ‖u‖^2 := by
  change ((z * u) * starRingEnd ℂ u).re = _
  rw [mul_assoc, Complex.mul_conj, Complex.mul_re]
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq]


/-- The dissipative and the expanding energies retain the same mixed error. -/
def Energy (Y : ℝ → Planes) (e M a b : ℝ) :=
  ∀ x ∈ Icc a b, ∃ p q : ℝ,
    HasDerivWithinAt (fun t => ‖Y t 0‖^2) p (Icc a b) x ∧
    HasDerivWithinAt (fun t => ‖Y t 1‖^2) q (Icc a b) x ∧
    |e*p + 2*‖Y x 0‖^2| ≤ 2*e*M*‖Y x 0‖*‖Y x 1‖ ∧
    |e*q - 2*x*‖Y x 1‖^2| ≤ 2*e*M*‖Y x 0‖*‖Y x 1‖

theorem energy_component {u v w d : ℂ} (he : 0 < e) (hw : ‖w‖ ≤ M) :
    |e * (2 * ⟪u, (1/e) • (d*u + e*w*v)⟫) - 2*d.re*‖u‖^2| ≤ 2*e*M*‖u‖*‖v‖ := by
  have eq : e * (2 * ⟪u, (1/e) • (d*u + e*w*v)⟫) - 2*d.re*‖u‖^2 =
      2*e * ⟪u,w*v⟫ := by
    rw [real_inner_smul_right, inner_add_right, diag_re, mul_assoc (e : ℂ),
      ← Complex.real_smul, real_inner_smul_right]
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < 2*e)]
  calc
    _ ≤ 2*e * (‖u‖ * ‖w*v‖) := by gcongr; exact abs_real_inner_le_norm _ _
    _ = 2*e*‖w‖*‖u‖*‖v‖ := by rw [norm_mul]; ring
    _ ≤ _ := by gcongr

theorem Slice.energy (h : D.Slice M) (he : 0 < e) {Y : ℝ → Planes}
    (ha : -3 ≤ a) (hb : b ≤ 4) (hy : Planes.ODE (D.field e ν) e a b Y) :
    Energy Y e M a b := by
  intro x hx
  obtain ⟨hB,hC⟩ := h.bound (Icc_subset_Icc ha hb hx)
  refine ⟨_,_, (planes_coord (hy x hx) 0).norm_sq, (planes_coord (hy x hx) 1).norm_sq, ?_, ?_⟩
  · simpa [field, sub_eq_add_neg] using energy_component
      (u := Y x 0) (v := Y x 1) (d := -1 + I*(1+ν)) he hB
  · have hbnd := energy_component (u := Y x 1) (v := Y x 0) (d := x+I) he hC
    rw [mul_right_comm _ ‖Y x 1‖ ‖Y x 0‖] at hbnd
    simpa only [field, PiLp.smul_apply, pair_snd, add_comm ((e : ℂ) * _ * _),
      add_re, ofReal_re, I_re, add_zero] using hbnd

end Oscillator
end ReturnLaws

