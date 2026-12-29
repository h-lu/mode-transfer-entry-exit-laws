module

public import Statement
public import Proofs.GradeDamping
public import Proofs.ScalarTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrated exterior scalar transport at the current parameter -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
open Lyapunov

def transStart (M : ℝ) := 2*M^2*(M*(1+M))
def transBody (M : ℝ) := 2*M^2*gain M*forceCost M + M
def transBound (M : ℝ) := Real.exp (driftCost M * (M+2))
def transError (M : ℝ) :=
  transBound M * (transStart M / decay M + transBody M*(M+2))
def weightErr (S : Scale q) (M u t : ℝ) :=
  transStart M * trail M S.η u t + transBody M * S.η * massRate S t

theorem transStart_pos (hm : 0 < M) : 0 < transStart M := by unfold transStart; positivity
theorem transBody_pos (hm : 0 < M) : 0 < transBody M := by
  have hg := gain_pos hm
  have hf := zero_lt_one.trans_le (forceCost_large hm)
  unfold transBody
  positivity
theorem transBound_pos (M : ℝ) : 0 < transBound M := Real.exp_pos _
theorem transError_pos (hm : 0 < M) : 0 < transError M := by
  have hh := transStart_pos hm
  have hb := transBody_pos hm
  have hp := transBound_pos M
  have hd := decay_pos hm
  unfold transError
  positivity

namespace Tail
variable (hT : G.Tail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem weight_cont : ContinuousOn (weightErr S M u) (Icc u v) := by
  have hh : Continuous (trail M S.η u) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv M S.η u x).continuousAt
  exact (hh.continuousOn.const_mul _).add ((hT.mass_cont hw).const_mul _)

theorem weight_bound (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    |G.modalSlope k S t (Z t) - G.drift k S t * G.modal k S t (Z t)| ≤
      weightErr S M u t * C := by
  have hu := left_mem_Icc.mpr hw.span.le
  have hp := hT.pos
  have he := hT.phys.tiny.eta_pos
  have hc := (gauge_nonneg _ _).trans (hB t ht)
  have hl := hw.loc _ ht
  have hd := hT.transverse_simple hw hZ hB ht
  have h₁ : M*(1+M)*gauge g (Z u)*fade M S.η 1 u t ≤ M*(1+M)*C*trail M S.η u t :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hB u hu) (by positivity))
      (fade_trail hp he ht.1) (fade_pos ..).le (by positivity)
  have h₂ : 2*M^2/|t| ≤ 2*M^2 := div_le_self (by positivity) (hT.radius hl)
  have h₃ : 1/|t|^2 ≤ massRate S t := le_add_of_nonneg_left hT.phys.tiny.pos.le
  refine (hT.residual hw ht _).trans ((add_le_add (mul_le_mul_of_nonneg_left
    (hd.trans (add_le_add h₁ le_rfl)) (by positivity)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hB t ht) (by positivity)) hp.le)).trans ?_)
  rw [mul_add]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (by positivity) (trail_pos ..).le)) le_rfl) le_rfl).trans ?_
  have hh := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ transBody M*S.η*C from
    mul_nonneg (mul_nonneg (transBody_pos hp).le he.le) hc)
  unfold weightErr transStart transBody at *
  simp only [div_eq_mul_inv,← inv_pow] at hh ⊢
  linarith only [hh]

theorem drift_range (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) :
    |∫ x in s..t, G.drift k S x| ≤ driftCost M * (M+2) := by
  rcases le_total s t with h|h
  · exact hT.drift_abs hw hT.conn hs ht h
  rw [intervalIntegral.integral_symm,abs_neg]
  exact hT.drift_abs hw hT.conn ht hs h

theorem growth_range (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) :
    1/transBound M ≤ Real.exp (∫ x in s..t, G.drift k S x) ∧
    Real.exp (∫ x in s..t, G.drift k S x) ≤ transBound M := by
  rw [transBound,one_div,← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp (hT.drift_range hw hs ht)


theorem weight_small (ht : t ∈ Icc u v) :
    transBound M * (∫ x in u..t, weightErr S M u x) ≤ transError M * S.η := by
  have hu := left_mem_Icc.mpr hw.span.le
  have he := hT.phys.tiny.eta_pos
  have hp := hT.pos
  have hc : Continuous (trail M S.η u) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv M S.η u x).continuousAt
  have hi := ((hT.mass_cont hw).mono (uIcc_subset_Icc hu ht)).intervalIntegrable (μ := volume)
  unfold weightErr
  rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable _ _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (trail_integral he hp u t)
    (transStart_pos hp).le) (mul_le_mul_of_nonneg_left (hT.mass_integral hw hu ht ht.1)
      (mul_nonneg (transBody_pos hp).le he.le))
  refine (mul_le_mul_of_nonneg_left hh (transBound_pos _).le).trans_eq ?_
  unfold transError
  ring

theorem transport (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    |G.modal k S t (Z t) - Real.exp (∫ x in u..t, G.drift k S x)*G.modal k S u (Z u)| ≤
      transError M * S.η * C := by
  have hc := (gauge_nonneg _ _).trans (hB _ ht)
  have hh := scalar_transport (f := fun x => G.modal k S x (Z x))
    (left_mem_Icc.mpr hw.span.le) ht ht.1 (hT.drift_cont hw)
    (fun _ hx => hT.drift_range hw hx ht) ((hT.weight_cont hw).mul_const C)
    (fun _ hx => ⟨_,hT.modal_deriv hw hZ hx,hT.weight_bound hw hZ hB hx⟩)
  rw [intervalIntegral.integral_mul_const,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hT.weight_small hw ht) hc)

end Tail
end Graded
end ReturnLaws
