module

public import Statement
public import Proofs.EntryIntegral
public import Proofs.JetClose

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Growth rates for parameter derivatives on unbounded time intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}


/-- An open parameter interval suffices even for the right derivatives at zero,
because the driving stop and the vector field have smooth extensions. -/
structure Zone (ι : Type) where
  family : Set ι
  params : Set ℝ
  opened : IsOpen params

/-- Index, fast time, and parameter, in that order. -/
abbrev Field (ι E : Type) := ι → ℝ → ℝ → E

def Smooth (S : Zone ι) (f : Field ι E) :=
  ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, ContDiffAt ℝ ∞ (f i t) e

def Bound (S : Zone ι) (f : Field ι E) :=
  ∃ C > 0, ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, ‖f i t e‖ ≤ C

/-- The constants may depend on the positive loss in the exponent.
This allows polynomial factors of arbitrary fixed degree. -/
def Rate (S : Zone ι) (a : ι → ℝ) (f : Field ι E) :=
  ∀ τ > 0, ∃ C > 0, ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params,
    ‖f i t e‖ ≤ C * Real.exp ((a i + τ)*t)

def part (f : Field ι E) : Field ι E := fun i t => deriv (f i t)
def nth (k : ℕ) (f : Field ι E) : Field ι E := fun i t => iteratedDeriv k (f i t)

structure Jet (S : Zone ι) (k : ℕ) (a : ι → ℝ) (f : Field ι E) : Prop where
  smooth : Smooth S f
  bound : ∀ j ≤ k, Rate S a (nth j f)

variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}

omit [NormedSpace ℝ E] in
theorem Rate.relax (h : Rate S a f) (hle : ∀ i ∈ S.family, a i ≤ b i) : Rate S b f := by
  intro τ hτ
  obtain ⟨C,hC,h₀⟩ := h τ hτ
  exact ⟨C,hC,fun i hi t ht e he => (h₀ i hi t ht e he).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add_left (hle i hi) _) ht)) hC.le)⟩

omit [NormedSpace ℝ E] in
theorem Rate.congr (h : Rate S a f)
    (heq : ∀ i ∈ S.family, ∀ t ≥ 0, EqOn (f i t) (g i t) S.params) :
    Rate S a g := by
  intro τ hτ
  obtain ⟨C,hC,h₀⟩ := h τ hτ
  exact ⟨C,hC,fun i hi t ht e he => by rw [← heq i hi t ht he]; exact h₀ i hi t ht e he⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Rate.sum_bound (h : Rate S a f) (h' : Rate S a u) {w : Field ι G}
    (hw : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, ‖w i t e‖ ≤ ‖f i t e‖ + ‖u i t e‖) :
    Rate S a w := by
  intro τ hτ
  obtain ⟨C,hC,h₀⟩ := h τ hτ
  obtain ⟨D,hD,h₁⟩ := h' τ hτ
  refine ⟨C+D,by positivity,fun i hi t ht e he => ?_⟩
  rw [add_mul]
  exact (hw i hi t ht e he).trans (add_le_add (h₀ i hi t ht e he) (h₁ i hi t ht e he))

omit [NormedSpace ℝ E] in
theorem Rate.add (h : Rate S a f) (h' : Rate S a g) : Rate S a (fun i t e => f i t e + g i t e) :=
  h.sum_bound h' fun _ _ _ _ _ _ => norm_add_le _ _

omit [NormedSpace ℝ E] in
theorem Rate.sub (h : Rate S a f) (h' : Rate S a g) : Rate S a (fun i t e => f i t e - g i t e) :=
  h.sum_bound h' fun _ _ _ _ _ _ => norm_sub_le _ _

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Rate.pair (h : Rate S a f) (h' : Rate S a u) : Rate S a (fun i t e => (f i t e,u i t e)) :=
  h.sum_bound h' fun _ _ _ _ _ _ => by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Rate.prod_bound (h : Rate S a f) (h' : Rate S b u) {w : Field ι G}
    (hw : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, ‖w i t e‖ ≤ ‖f i t e‖ * ‖u i t e‖) :
    Rate S (a+b) w := by
  intro τ hτ
  obtain ⟨C,hC,h₀⟩ := h _ (half_pos hτ)
  obtain ⟨D,hD,h₁⟩ := h' _ (half_pos hτ)
  refine ⟨C*D,by positivity,fun i hi t ht e he => ?_⟩
  refine (hw i hi t ht e he).trans ((mul_le_mul (h₀ i hi t ht e he)
    (h₁ i hi t ht e he) (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,← Real.exp_add,Pi.add_apply]
  exact le_of_eq (by ring_nf)

theorem Rate.apply (h : Rate S a B) (h' : Rate S b f) :
    Rate S (a+b) (fun i t e => B i t e (f i t e)) :=
  h.prod_bound h' fun _ _ _ _ _ _ => ContinuousLinearMap.le_opNorm _ _

theorem Rate.smul (h : Rate S a p) (h' : Rate S b f) :
    Rate S (a+b) (fun i t e => p i t e • f i t e) :=
  h.prod_bound h' fun _ _ _ _ _ _ => (norm_smul _ _).le

omit [NormedSpace ℝ E] in
theorem Rate.of_estimate (h : 0 < C)
    (hf : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, ‖f i t e‖ ≤ C * Real.exp (a i*t)) :
    Rate S a f := by
  intro τ hτ
  exact ⟨C,h,fun i hi t ht e he => (hf i hi t ht e he).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hτ.le) ht)) h.le)⟩

omit [NormedSpace ℝ E] in
theorem Rate.zero (S : Zone ι) (a : ι → ℝ) :
    Rate S a (fun _ _ _ => (0:E)) :=
  .of_estimate one_pos fun _ _ _ _ _ _ => by rw [norm_zero]; positivity

omit [NormedSpace ℝ E] in
theorem Bound.rate (h : Bound S f) : Rate S 0 f := by
  obtain ⟨C,hC,hf⟩ := h
  exact Rate.of_estimate hC fun i hi t ht e he => by simpa using hf i hi t ht e he

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Bound.pair (h : Bound S f) (h' : Bound S u) : Bound S (fun i t e => (f i t e,u i t e)) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hu⟩ := h'
  refine ⟨max C D,lt_max_of_lt_left hC,fun i hi t ht e he => ?_⟩
  rw [Prod.norm_def]
  exact max_le_max (hf i hi t ht e he) (hu i hi t ht e he)

omit [NormedSpace ℝ F] in
theorem Bound.map [FiniteDimensional ℝ E] (h : Bound S f) {φ : E → F}
    (hc : Continuous φ) : Bound S (fun i t e => φ (f i t e)) := by
  obtain ⟨C,_,hf⟩ := h
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) C).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 D,lt_max_of_lt_left one_pos,fun i hi t ht e he =>
    (hD _ (by simpa using hf i hi t ht e he)).trans (le_max_right _ _)⟩

end Layer
end ReturnLaws
