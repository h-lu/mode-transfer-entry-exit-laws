module

public import Statement
public import Proofs.OrderedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Joint dependence and absolute truncation of matrix Picard series -/

variable {n : ℕ} {a b s x e K : ℝ} {A : ℝ → Op n}

theorem picard_step (A : ℝ → Op n) (e s x : ℝ) (p : ℕ) :
    picard A e s (p+1) x = ∫ t in s..x, ((1/e) • A t) * picard A e s p t := by
  simp_rw [picard,op_smul_mul,intervalIntegral.integral_smul]

theorem picard_bound (hK : 0 ≤ K) (h : ∀ t ∈ Icc a b, ‖(1/e) • A t‖ ≤ K)
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) (p : ℕ) :
    ‖picard A e s p x‖ ≤ (K * |x-s|)^p / (p.factorial : ℝ) := by
  induction p generalizing x with
  | zero =>
    simp only [picard,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
  | succ j ih =>
    rw [picard_step]
    calc
      _ ≤ K * (K^j / (j.factorial : ℝ)) * (|x-s|^(j+1) / (j+1 : ℝ)) := by
        apply Volterra.integral_power_bound
        intro t ht
        have ht' := uIcc_subset_Icc hs hx ht
        apply (norm_mul_le _ _).trans
        apply (mul_le_mul (h _ ht') (ih ht') (norm_nonneg _) hK).trans
        rw [mul_pow]
        exact le_of_eq (by ring)
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_mul_eq_div_div,mul_pow,pow_succ]; ring

variable {X : Type} [TopologicalSpace X] {S : Set X}
    {F : X → ℝ → Op n} {ε : X → ℝ}

theorem param_picard (hs : s ∈ Icc a b)
    (h : ContinuousOn (fun z : X × ℝ => (1/ε z.1) • F z.1 z.2) (S ×ˢ Icc a b))
    (p : ℕ) : ContinuousOn (fun z : X × ℝ => picard (F z.1) (ε z.1) s p z.2) (S ×ˢ Icc a b) := by
  induction p with
  | zero => simp only [picard]; exact continuousOn_const
  | succ p ih =>
    simp_rw [picard_step]
    apply param_integral (S := S ×ˢ Icc a b) (T := Prod.snd)
      (f := fun (z : X × ℝ) t => (1 / ε z.1) • F z.1 t * picard (F z.1) (ε z.1) s p t)
      hs continuousOn_snd (fun _ hz => hz.2)
    have sub : MapsTo (fun z : (X × ℝ) × ℝ => (z.1.1,z.2)) ((S ×ˢ Icc a b) ×ˢ Icc a b)
        (S ×ˢ Icc a b) := fun _ hz => ⟨hz.1.1,hz.2⟩
    exact (h.mul ih).comp (by fun_prop) sub


set_option synthInstance.maxHeartbeats 160000 in
theorem param_evol (hs : s ∈ Icc a b) (hc : IsCompact S)
    (h : ContinuousOn (fun z : X × ℝ => (1/ε z.1) • F z.1 z.2) (S ×ˢ Icc a b)) :
    ContinuousOn (fun z : X × ℝ => evol (F z.1) (ε z.1) z.2 s) (S ×ˢ Icc a b) := by
  obtain ⟨K,hK⟩ := (hc.prod isCompact_Icc).exists_bound_of_continuousOn h
  apply continuousOn_tsum (param_picard hs h) (Real.summable_pow_div_factorial (|K| * (b-a)))
  intro p z hz
  have h₀ (t : ℝ) (ht : t ∈ Icc a b) : ‖(1 / ε z.1) • F z.1 t‖ ≤ |K| :=
    (hK (z.1,t) ⟨hz.1,ht⟩).trans (le_abs_self K)
  apply (picard_bound (abs_nonneg _) h₀ hs hz.2 p).trans
  have h₁ : |z.2-s| ≤ b-a := abs_le.mpr
    ⟨by linarith [hs.2,hz.2.1],by linarith [hs.1,hz.2.2]⟩
  gcongr

theorem continuous_evol_deriv (h : Continuous A) (s e x : ℝ) :
    HasDerivAt (fun t => evol A e t s) ((1/e) • (A x * evol A e x s)) x := by
  have hs : s ∈ Icc (min s x - 1) (max s x + 1) :=
    ⟨by linarith [min_le_left s x], by linarith [le_max_left s x]⟩
  have hx : Icc (min s x - 1) (max s x + 1) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith [min_le_right s x]) (by linarith [le_max_right s x])
  exact ((evolves_of_continuous h.continuousOn e _ hs).2 _ (mem_of_mem_nhds hx)).2.1.hasDerivAt hx

theorem continuous_solution_deriv (h : Continuous A) (s e x : ℝ) (w : Vec n) :
    HasDerivAt (fun t => evol A e t s w) ((1/e) • A x (evol A e x s w)) x := by
  simpa only [smul_apply,mul_apply_eq_comp,map_zero,add_zero] using
    (continuous_evol_deriv h s e x).clm_apply (hasDerivAt_const x w)

end ReturnLaws
