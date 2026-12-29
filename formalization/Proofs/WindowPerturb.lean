module

public import Statement
public import Proofs.WindowBlockBound
public import Proofs.WeightedKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Effect of the fourth-order residual on the normalized propagator -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

theorem root_square (he : 0 < η) (hu : η ≤ 1) : boundRoot η ^ 2 ≤ η⁻¹ := by
  rw [boundRoot,← Real.rpow_mul_natCast he.le,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge he hu (by norm_num)

theorem compare {g : ℝ → Op n} {μ : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hμ : ContinuousOn μ (Icc a b)) (he : 0 < η) (hu : η ≤ 1)
    (hC : 0 < C) (hM : 0 < M)
    (hv : Cap (normEvol g μ η) η a b C)
    (hr : ∀ x ∈ Icc a b, ‖f x - g x‖ ≤ M*η^4) :
    Propagator.Comparison f g μ (fun _ => 1) η a b (C/η) (M*η^3) (b-a) := by
  refine ⟨hf,hg,hμ,continuousOn_const,fun _ _ => one_pos,by positivity,by positivity,
    sub_nonneg.mpr hab.le,?_,?_,?_⟩
  · intro s hs t ht
    rw [mul_one,mul_one,div_eq_mul_inv]
    exact (hv.uniform hC.le he hu _ hs _ ht).trans (mul_le_mul_of_nonneg_left
      (root_square he hu) hC.le)
  · intro x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/η)]
    exact (mul_le_mul_of_nonneg_left (hr x hx) (by positivity : 0 ≤ 1/η)).trans_eq
      (by field_simp)
  intro s hs t ht
  rw [intervalIntegral.integral_const,smul_eq_mul,one_pow,mul_one]
  exact sub_le_sub ht.2 hs.1

theorem perturb {g : ℝ → Op n} {μ : ℝ → ℝ}
    (hp : Propagator.Comparison f g μ (fun _ => 1) η a b (C/η) (M*η^3) (b-a))
    (he : 0 < η) (hu : η ≤ 1) (hl : 0 < C*M*(b-a))
    (hk : C*M*(b-a)*η ≤ 1/2) :
    OnPairs a b fun s t =>
      ‖normEvol f μ η t s - normEvol g μ η t s‖ ≤ (2*C^2*(b-a)*M)*η := by
  have hw : C/η*(M*η^3)*(b-a) ≤ 1/2 := by
    rw [show C/η*(M*η^3)*(b-a) = C*M*(b-a)*η*η by field_simp]
    exact (mul_le_of_le_one_right (by positivity) hu).trans hk
  intro s hs t ht
  exact (hp.difference hs ht hw).trans_eq (by field_simp)

def rawFlow (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  normEvol (W.raw f η) (absc ∘ f) η

theorem Family.perturbation (h : W.Family F) : ∃ D > 0, ∀ᶠ q in approach,
    OnPairs W.a W.b fun s t =>
      ‖W.rawFlow (F q.1) q.2 t s - W.blockFlow (F q.1) q.2 t s‖ ≤ D*q.2 := by
  obtain ⟨C,hC,hc⟩ := h.block_bound
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and h.taylor).exists
  have hb := sub_pos.mpr h.span
  refine ⟨2*C^2*(W.b-W.a)*M,by positivity,?_⟩
  have hs := ScaleLimit.mul_small (C*M*(W.b-W.a)) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h.regular,hc,hm,step_small,step_limit.eventually hs] with q hi hv hr hu ht
  exact perturb (compare h.span hi.actual hi.model hi.rate hi.pos hu hC hM hv hr)
    hi.pos hu (by positivity) ht.le

end Window
end ReturnLaws
