module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-!
## Linear Volterra series on a closed interval

We allow the initial point anywhere on the interval. In particular the estimates
cover backward propagation, and the one-sided equations hold at both ends.
-/

namespace Volterra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b s x : ℝ}

theorem primitive {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ t in s..y, f t) (f x) (Icc a b) x := by
  let : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (uIcc_subset_Icc hs hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

omit [CompleteSpace E] in
theorem integral_power_bound {f : ℝ → E} {C : ℝ} {j : ℕ}
    (h : ∀ t ∈ uIcc s x, ‖f t‖ ≤ C * |t-s|^j) :
    ‖∫ t in s..x, f t‖ ≤ C * (|x-s|^(j+1) / (j+1 : ℝ)) := by
  rcases le_total s x with hsx|hxs
  · rw [uIcc_of_le hsx] at h
    calc
      _ ≤ ∫ t in s..x, C * (t-s)^j := by
        apply intervalIntegral.norm_integral_le_of_norm_le hsx
        · exact Eventually.of_forall fun t ht => by
            simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] using h t (Ioc_subset_Icc_self ht)
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun y => y^j), integral_pow,
          sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero, abs_of_nonneg (sub_nonneg.mpr hsx)]
  · rw [uIcc_of_ge hxs] at h
    rw [intervalIntegral.integral_symm, norm_neg]
    calc
      _ ≤ ∫ t in x..s, C * (s-t)^j := by
        apply intervalIntegral.norm_integral_le_of_norm_le hxs
        · exact Eventually.of_forall fun t ht => by
            simpa only [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr ht.2)]
              using h t (Ioc_subset_Icc_self ht)
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun y => y^j), integral_pow,
          sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hxs)]

variable {B : ℝ → E →L[ℝ] E} {q : ℕ → ℝ → E} {z : E}

/-- A uniform majorant from the actual recursion, with no restriction on interval length. -/
theorem majorant (hB : ContinuousOn B (Icc a b)) (hs : s ∈ Icc a b)
    (q0 : ∀ x, q 0 x = z)
    (step : ∀ j x, q (j+1) x = ∫ t in s..x, B t (q j t)) :
    (∀ j, ContinuousOn (q j) (Icc a b)) ∧
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j, ∀ x ∈ Icc a b, ‖q j x‖ ≤ u j := by
  constructor
  · intro j
    induction j with
    | zero =>
      rw [show q 0 = fun _ => z from funext q0]
      exact continuousOn_const
    | succ j ih =>
      rw [funext (step j)]
      exact fun x hx => (primitive (hB.clm_apply ih) hs hx).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have K0 := (norm_nonneg _).trans (hK s hs)
  have est : ∀ j : ℕ, ∀ x ∈ Icc a b,
      ‖q j x‖ ≤ ‖z‖ * (K * |x-s|)^j / (j.factorial : ℝ) := by
    intro j
    induction j with
    | zero => simp [q0]
    | succ j ih =>
      intro x hx
      rw [step]
      calc
        _ ≤ (K * (‖z‖ * K^j / (j.factorial : ℝ))) * (|x-s|^(j+1) / (j+1 : ℝ)) := by
          apply integral_power_bound
          intro t ht
          have ht' := uIcc_subset_Icc hs hx ht
          calc
            _ ≤ K * (‖z‖ * (K * |t-s|)^j / (j.factorial : ℝ)) :=
              ((B t).le_opNorm _).trans
                (mul_le_mul (hK _ ht') (ih _ ht') (norm_nonneg _) K0)
            _ = _ := by rw [mul_pow]; ring
        _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div, mul_pow, pow_succ]; ring
  refine ⟨_, (Real.summable_pow_div_factorial (K * (b-a))).mul_left ‖z‖, fun j x hx => ?_⟩
  rw [← mul_div_assoc]
  have d : |x-s| ≤ b-a := abs_le.mpr ⟨by linarith [hs.2,hx.1], by linarith [hs.1,hx.2]⟩
  exact (est j x hx).trans (by gcongr)

/-- The sum satisfies its integral equation and hence the endpoint-sensitive ODE. -/
theorem series (hB : ContinuousOn B (Icc a b)) (hs : s ∈ Icc a b)
    (q0 : ∀ x, q 0 x = z)
    (step : ∀ j x, q (j+1) x = ∫ t in s..x, B t (q j t)) :
    let Y := fun t => ∑' j, q j t
    Y s = z ∧ (∀ x ∈ Icc a b, Summable (fun j => ‖q j x‖)) ∧
    ∀ x ∈ Icc a b, HasDerivWithinAt Y (B x (Y x)) (Icc a b) x := by
  intro Y
  obtain ⟨hc,u,hu,hqu⟩ := majorant hB hs q0 step
  have hsum : ∀ x ∈ Icc a b, Summable (fun j => ‖q j x‖) :=
    fun x hx => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hqu j x hx) hu
  have hY : ContinuousOn Y (Icc a b) := continuousOn_tsum hc hu hqu
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have KR := (norm_nonneg _).trans (hK s hs)
  have eq : ∀ x ∈ Icc a b, Y x = z + ∫ t in s..x, B t (Y t) := by
    intro x hx
    have sub : uIoc s x ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hx)
    have hint : HasSum (fun j => ∫ t in s..x, B t (q j t)) (∫ t in s..x, B t (Y t)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun j _ => K * u j) (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
      · exact ((hB.clm_apply (hc j)).mono sub).aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun t ht => ((B t).le_opNorm _).trans ?_
        exact mul_le_mul (hK _ (sub ht)) (hqu j _ (sub ht)) (norm_nonneg _) KR
      · exact Eventually.of_forall fun _ _ => hu.mul_left K
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t ht => (B t).hasSum (hsum t (sub ht)).of_norm.hasSum
    exact ((hsum x hx).of_norm.tsum_eq_zero_add).trans (by simp_rw [q0, step]; rw [hint.tsum_eq])
  refine ⟨by simpa using eq s hs, hsum, fun x hx => ?_⟩
  exact ((primitive (hB.clm_apply hY) hs hx).const_add z).congr eq (eq _ hx)

omit [CompleteSpace E] in
/-- Uniqueness with a common starting point, even at an endpoint. -/
theorem unique {Y W : ℝ → E} (hB : ContinuousOn B (Icc a b))
    (hs : s ∈ Icc a b) (h0 : Y s = W s)
    (hY : ∀ x ∈ Icc a b, HasDerivWithinAt Y (B x (Y x)) (Icc a b) x)
    (hW : ∀ x ∈ Icc a b, HasDerivWithinAt W (B x (W x)) (Icc a b) x) :
    EqOn Y W (Icc a b) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let L : ℝ≥0 := ⟨K, (norm_nonneg _).trans (hK s hs)⟩
  have hL : ∀ x ∈ Icc a b, LipschitzOnWith L (B x) univ := by
    intro x hx
    exact ((B x).lipschitzWith.weaken (show ‖B x‖₊ ≤ L from hK x hx)).lipschitzOnWith
  have cy : ContinuousOn Y (Icc a b) := fun t ht => (hY _ ht).continuousWithinAt
  have cw : ContinuousOn W (Icc a b) := fun t ht => (hW _ ht).continuousWithinAt
  have l : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have r : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  apply EqOn.union
  · have hsub : Ioc a s ⊆ Icc a b := Ioc_subset_Icc_self.trans l
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t => B t) (s := fun _ => univ)
      (fun t ht => hL t (hsub ht)) (cy.mono l)
      (fun t ht => (hY t (hsub ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)) (fun _ _ => mem_univ _)
      (cw.mono l) (fun t ht => (hW t (hsub ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)) (fun _ _ => mem_univ _) h0
  · have hsub : Ico s b ⊆ Icc a b := Ico_subset_Icc_self.trans r
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t => B t) (s := fun _ => univ)
      (fun t ht => hL t (hsub ht)) (cy.mono r)
      (fun t ht => (hY t (hsub ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans ht.1, ht.2⟩)) (fun _ _ => mem_univ _)
      (cw.mono r) (fun t ht => (hW t (hsub ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans ht.1, ht.2⟩)) (fun _ _ => mem_univ _) h0

end Volterra

section
variable {n : ℕ} {A : ℝ → Op n} {a b s e : ℝ}

theorem op_smul_mul (r : ℝ) (X Y : Op n) : (r • X) * Y = r • (X*Y) :=
  ContinuousLinearMap.smul_comp r X Y

theorem op_mul_smul (r : ℝ) (X Y : Op n) : X * (r • Y) = r • (X*Y) :=
  ContinuousLinearMap.comp_smul X r Y

set_option synthInstance.maxHeartbeats 100000

theorem matrix_unique (hA : ContinuousOn A (Icc a b))
    {Y W : ℝ → Op n} (hs : s ∈ Icc a b) (h0 : Y s = W s)
    (hY : ∀ x ∈ Icc a b, HasDerivWithinAt Y ((1/e) • (A x * Y x)) (Icc a b) x)
    (hW : ∀ x ∈ Icc a b, HasDerivWithinAt W ((1/e) • (A x * W x)) (Icc a b) x) :
    EqOn Y W (Icc a b) :=
  Volterra.unique (B := fun x => (1/e) • ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) (A x))
    (ContinuousOn.const_smul
      ((ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)).continuous.comp_continuousOn hA) (1/e)) hs h0 hY hW

/-- The chronological matrix series in the statement is the fundamental solution. -/
theorem evolves_of_continuous (hA : ContinuousOn A (Icc a b)) (e : ℝ) :
    Evolves A e a b := by
  let B := fun t => (1/e) • ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) (A t)
  have hB : ContinuousOn B (Icc a b) := ContinuousOn.const_smul
    ((ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)).continuous.comp_continuousOn hA) (1/e)
  have eq (s : ℝ) (hs : s ∈ Icc a b) :
      evol A e s s = 1 ∧ (∀ x ∈ Icc a b, Summable (fun j => ‖picard A e s j x‖)) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => evol A e t s)
        ((1/e) • (A x * evol A e x s)) (Icc a b) x := by
    refine Volterra.series (q := picard A e s) (z := 1) hB hs
      (fun x => by rw [picard]) (fun j x => ?_)
    rw [picard]
    exact (intervalIntegral.integral_smul (1/e) (fun t => A t * picard A e s j t)).symm
  intro s hs
  obtain ⟨init,sm,der⟩ := eq _ hs
  refine ⟨init, fun x hx => ⟨sm x hx, der x hx, fun t ht => ?_⟩⟩
  refine matrix_unique (Y := fun r => evol A e r t * evol A e t s)
    (W := fun r => evol A e r s) hA ht (by rw [(eq _ ht).1, one_mul]) ?_ der hx
  intro r hr
  simpa only [op_smul_mul, mul_assoc] using
    ((eq t ht).2.2 r hr).mul_const (evol A e t s)

/-- A moving basis converts the exact evolution, including its two endpoints.
No derivative of the scalar normalization is used. -/
theorem Frame.conversion_of_continuous (F : Frame n) (hA : ContinuousOn A (Icc a b))
    (lmax : ℝ → ℝ) (e : ℝ) : F.Conversion A lmax a b e := by
  intro D M h
  have hD := evolves_of_continuous h.1 e
  have he := evolves_of_continuous hA e
  refine ⟨hD, fun s hs t ht => ?_⟩
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have conv : evol D e t s = F.R t * evol A e t s * F.L s := by
    refine matrix_unique (Y := fun r => evol D e r s)
      (W := fun r => F.R r * evol A e r s * F.L s)
      h.1 hs (by rw [(hD s hs).1, (he s hs).1, mul_one, (h.2.2 s hs).1.1])
      (fun x hx => ((hD s hs).2 x hx).2.1) ?_ ht'
    intro x hx
    have dr := (h.2.2 x hx).2.2.2
    have du := ((he s hs).2 x hx).2.1
    have sm (r : ℝ) (X Y : Op n) : r • (X-Y) = r • X - r • Y := smul_sub r X Y
    simpa only [Pi.mul_apply, op_smul_mul, op_mul_smul, sm, sub_mul,
      mul_assoc, sub_add_cancel] using (dr.mul du).mul_const (F.L s)
  simp only [normEvol, conv, op_smul_mul, op_mul_smul]

end

/-- The two-plane series also permits conjugate-linear terms. Only linearity
over the reals is used here. -/
theorem Planes.actual_of_linear {A : Planes.Field} {a b : ℝ} (e : ℝ)
    (hA : ∀ y, ContinuousOn (fun x => A x y) (Icc a b))
    (hadd : ∀ x y z, A x (y+z) = A x y + A x z)
    (hsmul : ∀ x (r : ℝ) y, A x (r • y) = r • A x y) :
    Planes.Actual A e a b := by
  let L (t : ℝ) : Planes →ₗ[ℝ] Planes :=
    { toFun := A t
      map_add' := hadd t
      map_smul' := hsmul t }
  let B := fun t => (1/e) • LinearMap.toContinuousLinearMap (L t)
  have hB : ContinuousOn B (Icc a b) :=
    continuousOn_clm_apply.mpr fun y => (hA y).const_smul (1/e)
  intro s hs z Y
  have recu (j : ℕ) (x : ℝ) :
      Planes.term A e s z (j+1) x = ∫ t in s..x, B t (Planes.term A e s z j t) := by
    change (1/e) • (∫ t in s..x, A t (Planes.term A e s z j t)) =
      ∫ t in s..x, (1/e) • A t (Planes.term A e s z j t)
    rw [intervalIntegral.integral_smul]
  obtain ⟨init,sm,der⟩ := Volterra.series (z := z) hB hs (fun _ => rfl) recu
  exact ⟨init, der, sm, fun W hw hw' => Volterra.unique hB hs (hw.trans init.symm) hw' der⟩

end ReturnLaws
