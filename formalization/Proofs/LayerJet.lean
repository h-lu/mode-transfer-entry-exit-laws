module

public import Statement
public import Proofs.LayerGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Parameter differentiation and algebra of uniform exponential estimates -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}
variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}


theorem nth_zero (f : Field ι E) : nth 0 f = f :=
  funext fun _ => funext fun _ => iteratedDeriv_zero

theorem nth_step (f : Field ι E) (k : ℕ) : nth (k+1) f = part (nth k f) :=
  funext fun _ => funext fun _ => iteratedDeriv_succ

theorem nth_part (f : Field ι E) (k : ℕ) : nth k (part f) = nth (k+1) f :=
  funext fun _ => funext fun _ => iteratedDeriv_succ'.symm

theorem Smooth.diff (h : Smooth S f) : Smooth S (part f) :=
  fun i hi t ht e he => cd_deriv (h i hi t ht e he) (by simp)

theorem Smooth.iterate (h : Smooth S f) (k : ℕ) : Smooth S (nth k f) := by
  induction k with
  | zero => rwa [nth_zero]
  | succ j ih => rw [nth_step]; exact ih.diff

theorem Smooth.der (h : Smooth S f) (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) :
    HasDerivAt (f i t) (part f i t e) e :=
  ((h i hi t ht e he).differentiableAt (by simp)).hasDerivAt

namespace Jet

theorem value (h : Jet S k a f) : Rate S a f := by
  simpa only [nth_zero] using h.bound 0 (Nat.zero_le _)

theorem start (hs : Smooth S f) (hv : Rate S a f) : Jet S 0 a f :=
  ⟨hs,fun j hj => by rwa [Nat.eq_zero_of_le_zero hj,nth_zero]⟩

theorem mono (h : Jet S k a f) (hj : j ≤ k) : Jet S j a f :=
  ⟨h.smooth,fun _ hp => h.bound _ (hp.trans hj)⟩

theorem relax (h : Jet S k a f) (ha : ∀ i ∈ S.family, a i ≤ b i) : Jet S k b f :=
  ⟨h.smooth,fun _ hj => (h.bound _ hj).relax ha⟩

theorem diff (h : Jet S (k+1) a f) : Jet S k a (part f) :=
  ⟨h.smooth.diff,fun j hj => by rw [nth_part]; exact h.bound _ (Nat.succ_le_succ hj)⟩

theorem step (hs : Smooth S f) (hv : Rate S a f) (hd : Jet S k a (part f)) :
    Jet S (k+1) a f := by
  refine ⟨hs,?_⟩
  rintro (_|j) hj
  · rwa [nth_zero]
  rw [← nth_part]
  exact hd.bound _ (Nat.le_of_succ_le_succ hj)

theorem grow (h : Jet S k a f) (ht : Rate S a (nth (k+1) f)) : Jet S (k+1) a f := by
  refine ⟨h.smooth,fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl|hh
  · exact ht
  exact h.bound j (Nat.le_of_lt_succ hh)

theorem iter (h : Jet S (k+j) a f) : Jet S k a (nth j f) := by
  induction j generalizing f with
  | zero => rwa [nth_zero]
  | succ j ih =>
    rw [← nth_part]
    exact ih h.diff

theorem congr (h : Jet S k a f)
    (heq : ∀ i ∈ S.family, ∀ t ≥ 0, EqOn (f i t) (g i t) S.params) :
    Jet S k a g := by
  have hh (i) (hi : i ∈ S.family) (t) (ht : 0 ≤ t) (e) (he : e ∈ S.params) :
      f i t =ᶠ[𝓝 e] g i t :=
    (eventually_mem_set.mpr (S.opened.mem_nhds he)).mono fun _ h => heq i hi t ht h
  refine ⟨fun i hi t ht e he =>
    (h.smooth _ hi _ ht _ he).congr_of_eventuallyEq (hh i hi t ht e he).symm,
    fun j hj => (h.bound j hj).congr ?_⟩
  exact fun i hi t ht _ he => (hh i hi t ht _ he).iteratedDeriv_eq j

theorem add (h : Jet S k a f) (hg : Jet S k a g) :
    Jet S k a (fun i t e => f i t e + g i t e) := by
  refine ⟨fun i hi t ht e he => (h.smooth _ hi _ ht _ he).add (hg.smooth _ hi _ ht _ he),
    fun j hj => ((h.bound j hj).add (hg.bound j hj)).congr ?_⟩
  exact fun i hi t ht e he => (iteratedDeriv_fun_add
    ((h.smooth i hi t ht e he).of_le (by simp)) ((hg.smooth i hi t ht e he).of_le (by simp))).symm

theorem sub (h : Jet S k a f) (hg : Jet S k a g) :
    Jet S k a (fun i t e => f i t e - g i t e) := by
  refine ⟨fun i hi t ht e he => (h.smooth _ hi _ ht _ he).sub (hg.smooth _ hi _ ht _ he),
    fun j hj => ((h.bound j hj).sub (hg.bound j hj)).congr ?_⟩
  exact fun i hi t ht e he => (iteratedDeriv_fun_sub
    ((h.smooth i hi t ht e he).of_le (by simp)) ((hg.smooth i hi t ht e he).of_le (by simp))).symm

theorem pair (h : Jet S k a f) (hu : Jet S k a u) :
    Jet S k a (fun i t e => (f i t e,u i t e)) := by
  have hs : Smooth S (fun i t e => (f i t e,u i t e)) := fun _ hi _ ht _ he =>
    (h.smooth _ hi _ ht _ he).prodMk (hu.smooth _ hi _ ht _ he)
  have hv := h.value.pair hu.value
  induction k generalizing f u with
  | zero => exact start hs hv
  | succ j ih =>
    apply step hs hv
    apply (ih h.diff hu.diff (fun _ hi _ ht _ he => (h.diff.smooth _ hi _ ht _ he).prodMk
      (hu.diff.smooth _ hi _ ht _ he)) (h.diff.value.pair hu.diff.value)).congr
    exact fun i hi t ht e he =>
      ((h.smooth.der hi ht he).prodMk (hu.smooth.der hi ht he)).deriv.symm

theorem apply (h : Jet S k a B) (hf : Jet S k b f) :
    Jet S k (a+b) (fun i t e => B i t e (f i t e)) := by
  induction k generalizing B f with
  | zero => exact start (fun _ hi _ ht _ he =>
      (h.smooth _ hi _ ht _ he).clm_apply (hf.smooth _ hi _ ht _ he)) (h.value.apply hf.value)
  | succ j ih =>
    refine step (fun _ hi _ ht _ he =>
      (h.smooth _ hi _ ht _ he).clm_apply (hf.smooth _ hi _ ht _ he)) (h.value.apply hf.value) ?_
    apply ((ih h.diff (hf.mono (Nat.le_succ j))).add
      (ih (h.mono (Nat.le_succ j)) hf.diff)).congr
    exact fun i hi t ht e he =>
      ((h.smooth.der hi ht he).clm_apply (hf.smooth.der hi ht he)).deriv.symm

theorem smul (h : Jet S k a p) (hf : Jet S k b f) :
    Jet S k (a+b) (fun i t e => p i t e • f i t e) := by
  induction k generalizing p f with
  | zero => exact start (fun _ hi _ ht _ he =>
      (h.smooth _ hi _ ht _ he).smul (hf.smooth _ hi _ ht _ he)) (h.value.smul hf.value)
  | succ j ih =>
    refine step (fun _ hi _ ht _ he =>
      (h.smooth _ hi _ ht _ he).smul (hf.smooth _ hi _ ht _ he)) (h.value.smul hf.value) ?_
    apply ((ih (h.mono (Nat.le_succ j)) hf.diff).add
      (ih h.diff (hf.mono (Nat.le_succ j)))).congr
    exact fun i hi t ht e he =>
      ((h.smooth.der hi ht he).smul (hf.smooth.der hi ht he)).deriv.symm

theorem fixed {y : ι → ℝ → E} (k : ℕ) (h : Rate S a (fun i t _ => y i t)) :
    Jet S k a (fun i t _ => y i t) := by
  refine ⟨fun _ _ _ _ _ _ => contDiffAt_const,?_⟩
  rintro (_|j) _
  · rwa [nth_zero]
  apply (Rate.zero S a).congr
  intro i _ t _ e _
  simp [nth,iteratedDeriv_const]

theorem zero (S : Zone ι) (k : ℕ) (a : ι → ℝ) :
    Jet S k a (fun _ _ _ => (0:E)) := fixed k (Rate.zero S a)

theorem map [FiniteDimensional ℝ E] (h : Jet S k 0 f) (hb : Bound S f)
    {φ : E → F} (hc : ContDiff ℝ ∞ φ) : Jet S k 0 (fun i t e => φ (f i t e)) := by
  induction k generalizing F φ with
  | zero => exact start (fun _ hi _ ht _ he =>
      hc.contDiffAt.comp _ (h.smooth _ hi _ ht _ he)) (hb.map hc.continuous).rate
  | succ j ih =>
    refine step (fun _ hi _ ht _ he =>
      hc.contDiffAt.comp _ (h.smooth _ hi _ ht _ he)) (hb.map hc.continuous).rate ?_
    have hh := (ih (h.mono (Nat.le_succ j))
      (hc.fderiv_right (m := ∞) (by simp))).apply h.diff
    rw [zero_add] at hh
    apply hh.congr
    exact fun _ hi _ ht _ he => (((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (h.smooth.der hi ht he)).deriv).symm

end Jet

end Layer
end ReturnLaws
