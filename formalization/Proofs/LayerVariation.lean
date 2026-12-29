module

public import Statement
public import Proofs.LayerMean

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Isolating the highest derivative in a smooth parameter variation -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}
variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}


def linear (φ : E → F) (f : Field ι E) : Field ι (E →L[ℝ] F) :=
  fun i t e => fderiv ℝ φ (f i t e)

def defect (k : ℕ) (φ : E → F) (f : Field ι E) : Field ι F :=
  fun i t e => nth (k+1) (fun i t e => φ (f i t e)) i t e -
    linear φ f i t e (nth (k+1) f i t e)

variable {φ : E → F}

theorem defect_zero (h : Smooth S f) (hc : ContDiff ℝ ∞ φ)
    (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) :
    defect 0 φ f i t e = 0 := by
  simp only [defect,nth,Nat.zero_add,iteratedDeriv_one,sub_eq_zero]
  exact ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (h.der hi ht he)).deriv

theorem defect_step (h : Smooth S f) (hc : ContDiff ℝ ∞ φ)
    (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) (k : ℕ) :
    part (defect k φ f) i t e + part (linear φ f) i t e (nth (k+1) f i t e) =
      defect (k+1) φ f i t e := by
  have h₁ : Smooth S (linear φ f) :=
    fun _ hi _ ht _ he => (hc.fderiv_right (by simp)).contDiffAt.comp _ (h _ hi _ ht _ he)
  have h₂ : Smooth S (fun i t e => φ (f i t e)) :=
    fun _ hi _ ht _ he => hc.contDiffAt.comp _ (h _ hi _ ht _ he)
  have hh := ((h₂.iterate (k+1)).der hi ht he).sub
    ((h₁.der hi ht he).clm_apply ((h.iterate (k+1)).der hi ht he))
  have hd := hh.deriv
  change part (defect k φ f) i t e = _ at hd
  rw [hd]
  unfold defect
  rw [nth_step _ (k+1),nth_step _ (k+1)]
  abel

theorem Twin.defects [FiniteDimensional ℝ E] [CompleteSpace F] (h : Twin S (k+j) a f g)
    (hf : Bound S f) (hg : Bound S g) (hc : ContDiff ℝ ∞ φ) :
    Twin S k a (defect j φ f) (defect j φ g) := by
  induction j generalizing k with
  | zero =>
    apply (Twin.same a (Jet.zero (E := F) S k 0)).congr
    · exact fun _ hi _ ht _ he => (defect_zero h.left.smooth hc hi ht he).symm
    exact fun _ hi _ ht _ he => (defect_zero h.right.smooth hc hi ht he).symm
  | succ j ih =>
    have h₁ : Twin S (k+1+j) a f g := by rwa [Nat.add_right_comm]
    have h₂ : Twin S (k+1) a (linear φ f) (linear φ g) :=
      (h₁.mono (Nat.le_add_right _ _)).map hf hg (hc.fderiv_right (by simp))
    apply ((ih h₁).diff.add (h₂.diff.apply h.iter)).congr
    · exact fun _ hi _ ht _ he => defect_step h.left.smooth hc hi ht he j
    exact fun _ hi _ ht _ he => defect_step h.right.smooth hc hi ht he j

theorem Twin.remainder_rate [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : Twin S j a f g) (hf : Bound S f) (hg : Bound S g) (hc : ContDiff ℝ ∞ φ) :
    Rate S a (fun i t e => defect j φ f i t e - defect j φ g i t e) := by
  have hh : Twin S (0+j) a f g := by rwa [Nat.zero_add]
  exact (hh.defects hf hg hc).delta.value

theorem nth_pair (hf : Smooth S f) (hu : Smooth S u)
    (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) (k : ℕ) :
    nth k (fun i t e => (f i t e,u i t e)) i t e = (nth k f i t e,nth k u i t e) := by
  induction k generalizing e with
  | zero => simp only [nth_zero]
  | succ k ih =>
    simp only [nth_step]
    have heq : nth k (fun i t e => (f i t e,u i t e)) i t =ᶠ[𝓝 e]
        fun x => (nth k f i t x,nth k u i t x) :=
      (eventually_mem_set.mpr (S.opened.mem_nhds he)).mono fun _ hx => ih hx
    exact (heq.deriv_eq).trans
      (((hf.iterate k).der hi ht he).prodMk ((hu.iterate k).der hi ht he)).deriv

theorem nth_delta (hf : Smooth S f) (hg : Smooth S g)
    (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) (k : ℕ) :
    nth k (fun i t e => f i t e - g i t e) i t e = nth k f i t e - nth k g i t e :=
  iteratedDeriv_fun_sub ((hf i hi t ht e he).of_le (by simp)) ((hg i hi t ht e he).of_le (by simp))

theorem nth_defect (hf : Smooth S f) (hg : Smooth S g) (hc : ContDiff ℝ ∞ φ)
    (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) (k : ℕ) :
    nth (k+1) (fun i t e => φ (f i t e) - φ (g i t e)) i t e =
      linear φ f i t e (nth (k+1) f i t e) - linear φ g i t e (nth (k+1) g i t e) +
        (defect k φ f i t e - defect k φ g i t e) := by
  have hs (y : Field ι E) (hy : Smooth S y) : Smooth S (fun i t e => φ (y i t e)) :=
    fun _ hi _ ht _ he => hc.contDiffAt.comp _ (hy _ hi _ ht _ he)
  rw [nth_delta (hs f hf) (hs g hg) hi ht he]
  unfold defect
  abel

end Layer
end ReturnLaws
