module

public import Statement
public import Proofs.LayerJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth divided differences and cancellation of parameter jets -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}
variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}


def mean (φ : E → F) (p : E × E) :=
  ∫ t in (0:ℝ)..1, fderiv ℝ φ (p.2 + t • (p.1 - p.2))

theorem mean_cd {φ : E → F} (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (mean φ) := by
  have hd := h.fderiv_right (m := ∞) (by simp)
  exact (hd.comp (f := fun z : (E × E) × ℝ =>
    z.1.2 + z.2 • (z.1.1-z.1.2)) (by fun_prop)).parametric_intervalIntegral

theorem mean_apply [CompleteSpace F] {φ : E → F} (h : ContDiff ℝ ∞ φ) (x y : E) :
    mean φ (x,y) (x-y) = φ x - φ y := by
  let p (t : ℝ) := y + t • (x-y)
  have hc : Continuous (fun t => fderiv ℝ φ (p t)) := (h.fderiv_right (m := ∞) (by simp)).continuous.comp
    (show Continuous p by unfold p; fun_prop)
  have hd (t : ℝ) : HasDerivAt p (x-y) t := by
    simpa only [one_smul,p] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have hf (t : ℝ) := (h.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t)
  change (∫ t in (0:ℝ)..1, fderiv ℝ φ (p t)) (x-y) = _
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  simpa only [Function.comp_apply,p,one_smul,add_sub_cancel,zero_smul,add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      ((hc.clm_apply continuous_const).intervalIntegrable 0 1)

theorem mean_zero [CompleteSpace F] (φ : E → F) (x : E) :
    mean φ (x,x) = fderiv ℝ φ x := by simp [mean]

/-- Two moderately growing jets whose difference has the specified rate. -/
structure Twin (S : Zone ι) (k : ℕ) (a : ι → ℝ) (f g : Field ι E) : Prop where
  left : Jet S k 0 f
  right : Jet S k 0 g
  delta : Jet S k a (fun i t e => f i t e - g i t e)

namespace Twin

theorem mono (h : Twin S k a f g) (hj : j ≤ k) : Twin S j a f g :=
  ⟨h.left.mono hj,h.right.mono hj,h.delta.mono hj⟩

theorem diff (h : Twin S (k+1) a f g) : Twin S k a (part f) (part g) :=
  ⟨h.left.diff,h.right.diff,h.delta.diff.congr fun _ hi _ ht _ he =>
    ((h.left.smooth.der hi ht he).sub (h.right.smooth.der hi ht he)).deriv⟩

theorem map [FiniteDimensional ℝ E] [CompleteSpace F] (h : Twin S k a f g) (hf : Bound S f)
    (hg : Bound S g) {φ : E → F} (hc : ContDiff ℝ ∞ φ) :
    Twin S k a (fun i t e => φ (f i t e)) (fun i t e => φ (g i t e)) := by
  refine ⟨h.left.map hf hc,h.right.map hg hc,?_⟩
  have hh := ((h.left.pair h.right).map (hf.pair hg) (mean_cd hc)).apply h.delta
  rw [zero_add] at hh
  exact hh.congr fun _ _ _ _ _ _ => mean_apply hc _ _

theorem apply (h : Twin S k a B B₁) (hf : Twin S k a f g) :
    Twin S k a (fun i t e => B i t e (f i t e)) (fun i t e => B₁ i t e (g i t e)) := by
  refine ⟨by simpa using h.left.apply hf.left,by simpa using h.right.apply hf.right,?_⟩
  have hh := h.delta.apply hf.left
  have hh' := h.right.apply hf.delta
  rw [add_zero] at hh
  rw [zero_add] at hh'
  apply (hh.add hh').congr
  intro i _ t _ e _
  dsimp only
  rw [sub_apply,map_sub,sub_add_sub_cancel]

theorem pair (h : Twin S k a f g) (hu : Twin S k a u u₁) :
    Twin S k a (fun i t e => (f i t e,u i t e)) (fun i t e => (g i t e,u₁ i t e)) :=
  ⟨h.left.pair hu.left,h.right.pair hu.right,h.delta.pair hu.delta⟩

theorem same (a : ι → ℝ) (h : Jet S k 0 f) : Twin S k a f f :=
  ⟨h,h,(Jet.zero S k a).congr fun _ _ _ _ _ _ => (sub_self _).symm⟩

theorem null (h : Jet S k a f) (ha : ∀ i ∈ S.family, a i ≤ 0) :
    Twin S k a f (fun _ _ _ => 0) :=
  ⟨h.relax ha,Jet.zero S k 0,h.congr fun _ _ _ _ _ _ => (sub_zero _).symm⟩

theorem add (h : Twin S k a f g) (h' : Twin S k a f₁ g₁) :
    Twin S k a (fun i t e => f i t e + f₁ i t e) (fun i t e => g i t e + g₁ i t e) := by
  refine ⟨h.left.add h'.left,h.right.add h'.right,(h.delta.add h'.delta).congr ?_⟩
  intro i _ t _ e _
  dsimp only
  abel

theorem congr (h : Twin S k a f g)
    (hl : ∀ i ∈ S.family, ∀ t ≥ 0, EqOn (f i t) (f₁ i t) S.params)
    (hr : ∀ i ∈ S.family, ∀ t ≥ 0, EqOn (g i t) (g₁ i t) S.params) :
    Twin S k a f₁ g₁ :=
  ⟨h.left.congr hl,h.right.congr hr,h.delta.congr fun _ hi _ ht _ he =>
    congrArg₂ (· - ·) (hl _ hi _ ht he) (hr _ hi _ ht he)⟩

theorem iter (h : Twin S (k+j) a f g) : Twin S k a (nth j f) (nth j g) := by
  induction j generalizing f g with
  | zero => rwa [nth_zero,nth_zero]
  | succ j ih =>
    rw [← nth_part,← nth_part]
    exact ih h.diff

end Twin

end Layer
end ReturnLaws
