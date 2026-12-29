module

public import Statement
public import Proofs.EntryIntegrand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One-sided derivatives of the nonlinear integral on the entire half-line -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer

namespace ValidIntegral

def initial (P : Passage n d m) (δ : ℝ) (T : DualSeries n) (j : ℕ) (e : ℝ) :=
  Adjoint.poly T.row j P.a e (δ • P.θ)

theorem initial_cd (P : Passage n d m) (δ : ℝ) (T : DualSeries n) (j : ℕ) :
    ContDiff ℝ ∞ (initial P δ T j) :=
  (Adjoint.poly_e T.row j P.a).clm_apply contDiff_const

variable (A : P.ValidIntegral X δ T k)

def value (e : ℝ) := initial P δ T k e + ∫ t in Ici (0:ℝ), A.f e t

theorem origin : 0 ∈ A.U := A.inside (left_mem_Icc.mpr A.radius.le)

theorem value_cd : ContDiffOn ℝ ∞ A.value A.U :=
  (initial_cd _ _ _ _).contDiffOn.add (A.control.cd le_rfl)

theorem value_eq : EqOn A.value (P.seriesValue X δ T k) (Icc 0 A.r) :=
  fun _ he => congrArg (initial P δ T k _ + ·)
    (setIntegral_congr_fun measurableSet_Ici (A.agrees _ he))

theorem regular : ContDiffOn ℝ ∞ (P.seriesValue X δ T k) (Icc 0 A.r) ∧
    ∀ e ∈ Icc 0 A.r, IntegrableOn (P.integrand X δ T k e) (Ici 0) := by
  refine ⟨(A.value_cd.mono A.inside).congr A.value_eq.symm,fun e he => ?_⟩
  have h := A.control.integrable_on (le_refl 0) (A.inside he) 0
  rw [variation_zero] at h
  exact h.congr_fun (A.agrees _ he) measurableSet_Ici

theorem integral_coeff (j : ℕ) :
    coeff j (fun e => ∫ t in Ici (0:ℝ), A.f e t) =
      ∫ t in Ici (0:ℝ), coeff j (fun e => A.f e t) := by
  have hi := (A.control.cd (le_refl 0)).contDiffAt (A.control.opened.mem_nhds A.origin)
  rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hi.of_le (by simp)) le_rfl,A.control.pass le_rfl j A.origin,integralJet,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  dsimp only
  rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    ((A.control.smooth 0 A.origin t ht).of_le (by simp)) le_rfl]
  rfl

include A in
theorem series_coeff (j : ℕ) :
    coeff j (P.seriesValue X δ T k) =
      coeff j (initial P δ T k) +
        ∫ t in Ici (0:ℝ), coeff j (fun e => P.integrand X δ T k e t) := by
  have hr : ∀ᶠ e in 𝓝[≥] (0:ℝ), e ∈ Icc 0 A.r := Icc_mem_nhdsGE A.radius
  have hh : A.value =ᶠ[𝓝[≥] 0] P.seriesValue X δ T k := hr.mono fun _ he => A.value_eq he
  rw [← Adjoint.right_coeff hh j]
  unfold value
  rw [coeff_add (initial_cd _ _ _ _).contDiffAt
    ((A.control.cd le_rfl).contDiffAt (A.control.opened.mem_nhds A.origin)),A.integral_coeff]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  exact Adjoint.right_coeff (hr.mono fun _ he => A.agrees _ he ht) _

variable {X' : ℝ → ℝ} {T' : DualSeries n} {k' : ℕ}
include A in
theorem compare (A' : P.ValidIntegral X' δ T' k')
    (h₀ : coeff j (initial P δ T k) = coeff j (initial P δ T' k'))
    (h : ∀ t ≥ 0, coeff j (fun e => P.integrand X δ T k e t) =
      coeff j (fun e => P.integrand X' δ T' k' e t)) :
    coeff j (P.seriesValue X δ T k) = coeff j (P.seriesValue X' δ T' k') := by
  rw [A.series_coeff,A'.series_coeff,h₀]
  exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ici h)

include A in
theorem bound : ∃ d > 0, ∃ C > 0, ∃ r > 0, ∀ e ∈ Icc 0 r, ∀ t ≥ 0,
    ‖P.integrand X δ T k e t‖ ≤ C * Real.exp (-d*t) := by
  obtain ⟨d,hd,C,hC,h⟩ := A.control.major 0
  rw [variation_zero] at h
  exact ⟨d,hd,C,hC,A.r,A.radius,fun e he t ht => by
    rw [← A.agrees e he ht]
    exact h t ht e (A.inside he)⟩

end ValidIntegral
end Passage
end ReturnLaws
