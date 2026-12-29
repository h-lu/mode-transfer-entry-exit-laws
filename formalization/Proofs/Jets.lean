module

public import Statement
public import Proofs.Short

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth parameter dependence and exact one-sided Taylor coefficients -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E}

theorem partial_smooth {f : E → ℝ → F} {g : E → ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,g p))
    (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => deriv (f x) (g x)) p := by
  have h : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (f x) (g x)) p :=
    hf.fderiv hg (by simp)
  exact h.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem partial_iterated {f : E → ℝ → F} {g : E → ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,g p))
    (hg : ContDiffAt ℝ ∞ g p) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun x => iteratedDeriv i (f x) (g x)) p := by
  induction i generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hf.comp p (contDiffAt_id.prodMk hg)
  | succ i ih =>
    simp only [iteratedDeriv_succ']
    apply ih (f := fun x => deriv (f x))
    apply partial_smooth (f := fun x : E × ℝ => f x.1) (g := Prod.snd) _ contDiffAt_snd
    exact hf.comp ((p,g p),g p) (f := fun x : (E × ℝ) × ℝ => (x.1.1,x.2)) (by fun_prop)

theorem coeff_smooth {f : E → ℝ → F}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,0)) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun x => coeff i (f x)) p := by
  have hd := partial_iterated (g := fun _ => 0) hf contDiffAt_const i
  have he := (hf.of_le (m := i) (by simp)).eventually (by simp)
  have h₀ : ContinuousAt (fun x : E => (x,(0:ℝ))) p := by fun_prop
  apply (contDiffAt_const (c := (i.factorial:ℝ)⁻¹) |>.smul hd).congr_of_eventuallyEq
  filter_upwards [h₀.eventually he] with x hx
  have h' : ContDiffAt ℝ i (f x) 0 :=
    hx.comp _ (f := fun t : ℝ => (x,t)) (by fun_prop)
  exact congrArg ((i.factorial : ℝ)⁻¹ • ·)
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) h' le_rfl)


@[simp] theorem coeff_zero (f : ℝ → E) : coeff 0 f = f 0 := by
  simp [coeff,iteratedDerivWithin_zero]

theorem coeff_congr {f g : ℝ → E} (h : f =ᶠ[𝓝 0] g) (i : ℕ) :
    coeff i f = coeff i g := by
  unfold coeff
  rw [(h.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq h.eq_of_nhds]

theorem coeff_add {f g : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (i : ℕ) : coeff i (fun t => f t + g t) = coeff i f + coeff i g := by
  change coeff i (f+g) = _
  unfold coeff
  rw [iteratedDerivWithin_add le_rfl (uniqueDiffOn_Ici 0)
    (hf.of_le (by simp)).contDiffWithinAt (hg.of_le (by simp)).contDiffWithinAt,smul_add]

theorem power_at_zero (d i : ℕ) :
    iteratedDerivWithin i (fun t : ℝ => t^d) (Ici 0) 0 =
    if i = d then (d.factorial : ℝ) else 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (by fun_prop) le_rfl,
    iteratedDeriv_pow]
  rcases lt_trichotomy i d with h|rfl|h
  · rw [zero_pow (by omega),mul_zero,ite_eq_right h.ne]
  · simp [Nat.descFactorial_self]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,zero_mul,ite_eq_right h.ne']

theorem coeff_monomial {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) {d i : ℕ} (hi : i ≤ d) :
    coeff i (fun t => t^d • f t) = if i = d then f 0 else 0 := by
  change coeff i ((fun t : ℝ => t^d) • f) = _
  unfold coeff
  rw [iteratedDerivWithin_smul le_rfl (uniqueDiffOn_Ici 0) (by fun_prop)
    (hf.of_le (by simp)).contDiffWithinAt]
  simp only [power_at_zero]
  rw [Finset.sum_eq_single i]
  · by_cases he : i = d
    · subst d
      simp only [↓reduceIte,Nat.choose_self,one_smul,Nat.sub_self,iteratedDerivWithin_zero]
      exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)) _
    · simp [he]
  · intro b hb hb'
    rw [Finset.mem_range] at hb
    have hbd : b ≠ d := by omega
    simp [hbd]
  · simp

end ReturnLaws

