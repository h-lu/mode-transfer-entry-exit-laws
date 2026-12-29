module

public import Statement
public import Proofs.GradeForces

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform propagation with separate top and bottom forcing envelopes -/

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
namespace Tail
variable (hT : G.Tail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem top_estimate {P : ℝ → Vec g} {U : ℝ → ℝ} (ht : t ∈ Icc u v)
    (hu : Envelope u v S.η M 1 U)
    (hd : ∀ x ∈ Icc u v, ∃ z, HasDerivWithinAt P
      ((|x|/S.η) • G.topOp k S σ x (P x) + z) (Icc u v) x ∧ ‖z‖ ≤ U x) :
    ‖P t‖ ≤ M*‖P u‖*fade M S.η 1 u t + gain M*S.η*U t := by
  have he := hT.phys.tiny.eta_pos
  have hr : Ready (G.topOp k S σ) u v S.η M := ⟨hT.top_control hw,he,hT.ready⟩
  refine hr.fast_estimate (abs_one) ?_ hu (left_mem_Icc.mpr hw.span.le) ht
    (by simpa using ht.1)
  intro x hx
  have hl := hw.loc _ hx
  have hp := abs_pos.mpr (hT.ne hl)
  obtain ⟨z,hz,hb⟩ := hd _ hx
  refine ⟨S.η/|x|,by positivity,div_le_self he.le (hT.radius hl),z,?_,
    hb.trans (le_add_of_nonneg_left (mul_nonneg hT.pos.le (norm_nonneg _)))⟩
  rwa [one_div,inv_div]

theorem bot_estimate {P : ℝ → Vec (n-g)} {U : ℝ → ℝ} (ht : t ∈ Icc u v)
    (hu : Envelope u v S.η M 1 U)
    (hd : ∀ x ∈ Icc u v, ∃ z, HasDerivWithinAt P
      ((1/(S.η*S.α)) • G.bottomOp k S σ x (P x) + z) (Icc u v) x ∧ ‖z‖ ≤ U x) :
    ‖P t‖ ≤ M*‖P u‖*fade M S.η 1 u t + gain M*S.η*U t := by
  have he := hT.phys.tiny.eta_pos
  have hr : Ready (G.bottomOp k S σ) u v S.η M := ⟨hT.bottom_control hw,he,hT.ready⟩
  refine hr.fast_estimate abs_one ?_ hu (left_mem_Icc.mpr hw.span.le) ht
    (by simpa using ht.1)
  intro x hx
  obtain ⟨z,hz,hb⟩ := hd _ hx
  exact ⟨S.η*S.α,mul_pos he hT.phys.tiny.pos,mul_le_of_le_one_right he.le hT.phys.tiny.alpha,
    z,hz,hb.trans (le_add_of_nonneg_left (mul_nonneg hT.pos.le (norm_nonneg _)))⟩

theorem reciprocal {F : ℝ} (hf : 0 ≤ F) :
    Envelope u v S.η M 1 (fun t => F/|t|) :=
  Envelope.reciprocal hT.phys.tiny.eta_pos hT.slow (fun _ ht => hT.radius (hw.loc _ ht)) hf

theorem transverse_decay (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    ‖G.transverse k S t (Z t)‖ ≤
      M*‖G.transverse k S u (Z u)‖*fade M S.η 1 u t +
        gain M*S.η*(forceCost M*C/|t|) := by
  have hc := (gauge_nonneg _ _).trans (hB t ht)
  have hp := zero_lt_one.trans_le (forceCost_large hT.pos)
  refine hT.top_estimate hw (P := fun x => G.transverse k S x (Z x)) ht
    (hT.reciprocal hw (mul_nonneg hp.le hc)) ?_
  intro x hx
  refine ⟨_,hT.transverse_deriv hw hZ hx,(hT.trans_force hw hx _).trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x hx) hp.le)
    (abs_nonneg _)

theorem bottom_decay (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    ‖sndC g n (Z t)‖ ≤ M*‖sndC g n (Z u)‖*fade M S.η 1 u t +
        gain M*S.η*(S.α^(k-1)*C/|t|) := by
  have hc := (gauge_nonneg _ _).trans (hB t ht)
  have hp := pow_pos hT.phys.tiny.pos (k-1)
  refine hT.bot_estimate hw (P := low g Z) ht
    (hT.reciprocal hw (mul_nonneg hp.le hc)) ?_
  intro x hx
  refine ⟨G.botNoise k S x (Z x),hZ.bot x hx,
    (hT.noise (hw.loc _ hx) _).2.trans ?_⟩
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x hx) hp.le)
    (abs_nonneg _)

theorem transverse_simple (hZ : G.Travels k S σ u v Z)
    (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C) (ht : t ∈ Icc u v) :
    ‖G.transverse k S t (Z t)‖ ≤
      M*(1+M)*gauge g (Z u)*fade M S.η 1 u t + gain M*S.η*(forceCost M*C/|t|) := by
  refine (hT.transverse_decay hw hZ hB ht).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc M (1+M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hT.transverse_bound (hw.loc _ (left_mem_Icc.mpr hw.span.le)) _) hT.pos.le)
      (fade_pos ..).le

omit hw in
theorem fade_small (ht : t ∈ Icc u v) : fade M S.η 1 u t ≤ 1 :=
  fade_le hT.pos hT.phys.tiny.eta_pos (by simpa using ht.1)

theorem bottom_simple (hZ : G.Travels k S σ u v Z)
    (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C) (ht : t ∈ Icc u v) :
    ‖sndC g n (Z t)‖ ≤
      M*gauge g (Z u)*fade M S.η 1 u t + gain M*S.η*C := by
  have he := hT.phys.tiny.eta_pos
  have hc := (gauge_nonneg _ _).trans (hB t ht)
  have hp := pow_nonneg hT.phys.tiny.pos.le (k-1)
  refine (hT.bottom_decay hw hZ hB ht).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.pos.le)
      (fade_pos ..).le) ?_)
  exact mul_le_mul_of_nonneg_left ((div_le_self (mul_nonneg hp hc)
    (hT.radius (hw.loc _ ht))).trans (mul_le_of_le_one_left hc
      (pow_le_one₀ hT.phys.tiny.pos.le hT.phys.tiny.alpha))) (mul_nonneg (gain_pos hT.pos).le he.le)

end Tail
end Graded
end ReturnLaws
