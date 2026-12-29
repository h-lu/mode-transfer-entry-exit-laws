module

public import Statement
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth division by a scalar variable with parameters -/

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → ℝ → E} {x a b : ℝ}

/-- Integration on a fixed interval preserves smoothness at a parameter point. -/
theorem smooth_average {F : H → ℝ → E} {p : H}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (Function.uncurry F) (p,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in a..b, F y t) p := by
  apply contDiffAt_infty.mpr
  intro j
  have ht : ∀ᶠ y in 𝓝 p, ∀ t ∈ uIcc a b, ContDiffAt ℝ j (Function.uncurry F) (y,t) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually
      fun t ht => ((h t ht).of_le (m := j) (by simp)).eventually (by simp)
  obtain ⟨u,hu,ho,hp⟩ := mem_nhds_iff.mp ht
  have h' : ContDiffOn ℝ j (Function.uncurry F) (u ×ˢ uIcc a b) :=
    fun y hy => (hu hy.1 _ hy.2).contDiffWithinAt
  exact (ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (j:ℕ∞)) ho h').contDiffAt
    (ho.mem_nhds hp)

/-- The extended difference quotient of f in its first variable. -/
def quotient₀ (f : ℝ → ℝ → E) (e x : ℝ) :=
  ∫ t in (0:ℝ)..1, deriv (fun s => f s x) (t*e)

theorem quotient₀_smooth_at {e : ℝ} (h : ∀ t ∈ uIcc (0:ℝ) 1,
    ContDiffAt ℝ ∞ (Function.uncurry f) (t*e,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (quotient₀ f)) (e,x) := by
  apply smooth_average (a := 0) (b := 1) (F := fun (z : ℝ × ℝ) t => deriv (fun s => f s z.2) (t*z.1))
  intro t ht
  apply partial_smooth (f := fun z : (ℝ × ℝ) × ℝ => fun s => f s z.1.2)
    (g := fun z => z.2*z.1.1) _ (by fun_prop)
  exact (h t ht).comp (((e,x),t),t*e) (f := fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.2,z.1.1.2))
    (by fun_prop)

variable [CompleteSpace E]

theorem quotient₀_zero (f : ℝ → ℝ → E) (x : ℝ) :
    quotient₀ f 0 x = deriv (fun s => f s x) 0 := by
  simp [quotient₀]


omit [CompleteSpace E] in
theorem quotient₀_smooth (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (quotient₀ f)) (0,x) :=
  quotient₀_smooth_at fun t _ => by simpa only [mul_zero] using h

theorem quotient₀_mul {e : ℝ}
    (h : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ 1 (fun s => f s x) (t*e)) :
    e • quotient₀ f e x = f e x - f 0 x := by
  unfold quotient₀
  rw [← intervalIntegral.integral_smul]
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (t*e) x) (e • deriv (fun s => f s x) (t*e)) t := by
    have h' : HasDerivAt (fun t => t*e) e t := by
      simpa using (hasDerivAt_id' t).mul_const e
    exact ((h t ht).differentiableAt one_ne_zero).hasDerivAt.scomp t h'
  have hc : ContinuousOn (fun t => e • deriv (fun s => f s x) (t*e)) (uIcc 0 1) := by
    intro t ht
    exact (((cd_deriv (m := 0) (h t ht) (by simp)).continuousAt.comp
      (f := fun t => t*e) (by fun_prop)).const_smul e).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,one_mul,zero_mul]

omit [CompleteSpace E] in
theorem near_segments {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in 𝓝 ((0:ℝ),x), P z) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), ∀ t ∈ uIcc (0:ℝ) 1, P (t*z.1,z.2) := by
  apply isCompact_uIcc.eventually_forall_of_forall_eventually
  intro t _
  have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (z.2*z.1.1,z.1.2)) ((0,x),t) := by fun_prop
  exact hc.eventually (by simpa using h)

theorem quotient₀_near (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x)) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), z.1 • quotient₀ f z.1 z.2 = f z.1 z.2 - f 0 z.2 := by
  filter_upwards [near_segments ((h.of_le (m := 1) (by simp)).eventually (by simp))] with z hz
  apply quotient₀_mul
  exact fun t ht => (hz t ht).comp (t*z.1) (f := fun s => (s,z.2)) (by fun_prop)


theorem linear_factor_jet {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g b) (i : ℕ) :
    iteratedDeriv (i+1) (fun x => (x-b)*g x) b = (i+1:ℝ)*iteratedDeriv i g b := by
  have hd (k : ℕ) :
      iteratedDeriv k (fun x => x-b) b = if k = 1 then 1 else 0 := by
    change iteratedDeriv k (id - (fun _ => b)) b = _
    rw [iteratedDeriv_sub contDiffAt_id contDiffAt_const,iteratedDeriv_const,iteratedDeriv_id]
    split_ifs <;> first | omega | simp
  rw [iteratedDeriv_fun_mul (f := fun x => x-b) (g := g) (by fun_prop) (h.of_le (by simp)),
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [hd]
  · intro k _ hk
    simp [hd,hk]

theorem smooth_factor {g : ℝ → ℝ} (h : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ g y)
    (h₀ : g b = 0) :
    ∃ G : ℝ → ℝ, (∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ G y) ∧
      (∀ᶠ y in 𝓝 b, g y = (y-b)*G y) := by
  let f := fun s (_ : ℝ) => g (s+b)
  have hf : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), ContDiffAt ℝ ∞ (Function.uncurry f) z := by
    have hc : ContinuousAt (fun z : ℝ × ℝ => z.1+b) (0,0) := by fun_prop
    filter_upwards [hc.eventually (by simpa using h :
      ∀ᶠ t in 𝓝 ((0:ℝ)+b), ContDiffAt ℝ ∞ g t)] with z hz
    exact hz.comp z (f := fun z => z.1+b) (by fun_prop)
  have ht : Tendsto (fun y : ℝ => (y-b,(0:ℝ))) (𝓝 b) (𝓝 (0,0)) := by
    simpa using (show ContinuousAt (fun y : ℝ => (y-b,(0:ℝ))) b by fun_prop).tendsto
  refine ⟨fun y => quotient₀ f (y-b) 0,?_,?_⟩
  · filter_upwards [ht.eventually (near_segments hf)] with y hy
    exact (quotient₀_smooth_at (e := y-b) (x := 0) hy).comp y
      (f := fun y => (y-b,0)) (by fun_prop)
  · filter_upwards [ht.eventually (quotient₀_near hf.self_of_nhds)] with y hy
    simpa only [f,smul_eq_mul,sub_add_cancel,zero_add,h₀,sub_zero] using hy.symm


theorem smooth_power_factor {g : ℝ → ℝ} {n : ℕ}
    (h : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ g y)
    (hz : ∀ i < n, iteratedDeriv i g b = 0) :
    ∃ G : ℝ → ℝ, (∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ G y) ∧
      (∀ᶠ y in 𝓝 b, g y = (y-b)^n * G y) ∧ G b = iteratedDeriv n g b / n.factorial := by
  induction n generalizing g with
  | zero => exact ⟨g,h,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨H,hH,he⟩ := smooth_factor h (by simpa using hz 0 (by omega))
    have hd (i : ℕ) :
        iteratedDeriv (i+1) g b = (i+1:ℝ)*iteratedDeriv i H b :=
      (EventuallyEq.iteratedDeriv_eq _ he).trans (linear_factor_jet hH.self_of_nhds _)
    have hz' (i) (hi : i < n) : iteratedDeriv i H b = 0 := by
      have hh := hz (i+1) (by omega)
      rw [hd] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by positivity)
    obtain ⟨G,hG,he',hG'⟩ := ih hH hz'
    refine ⟨G,hG,?_,?_⟩
    · filter_upwards [he,he'] with y hy hy'
      rw [hy,hy',pow_succ]
      ring
    · rw [hG',hd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp

end ReturnLaws
