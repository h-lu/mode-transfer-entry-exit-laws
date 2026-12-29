module

public import Statement
public import Proofs.Lyapunov
public import Proofs.Comparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common energy estimate for forward and backward stable systems -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B H : ℝ → Op n} {A M : Op n} {x y z v : Vec n}
variable {a b s t r d e C K F G ξ : ℝ} {f : ℝ → Vec n} {U : ℝ → ℝ}

def metric (B : ℝ → Op n) (t : ℝ) := form (B t)

structure Control (B : ℝ → Op n) (a b K : ℝ) : Prop where
  large : 1 ≤ K
  stable : ∀ x ∈ Icc a b, Below (B x) 0
  diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ (metric B) x
  bound : ∀ x ∈ Icc a b, ‖metric B x‖ ≤ K
  rate : ∀ x ∈ Icc a b, ‖deriv (metric B) x‖ ≤ K
  lower : ∀ x ∈ Icc a b, ∀ y, ‖y‖^2 ≤ K*energy (metric B x) y

theorem Control.pos (h : Control B a b K) : 0 < K := one_pos.trans_le h.large

theorem Control.mono (h : Control B a b K) (ht : K ≤ C) : Control B a b C := by
  refine ⟨h.large.trans ht,h.stable,h.diff,fun _ hx => (h.bound _ hx).trans ht,
    fun _ hx => (h.rate _ hx).trans ht,?_⟩
  intro s hs x
  exact (h.lower _ hs x).trans (mul_le_mul_of_nonneg_right ht (nonnegative (h.stable _ hs) x))

theorem Control.sub {c u : ℝ} (h : Control B a b K) (hs : Icc c u ⊆ Icc a b) :
    Control B c u K :=
  ⟨h.large,fun _ hx => h.stable _ (hs hx),fun _ hx => h.diff _ (hs hx),
    fun _ hx => h.bound _ (hs hx),fun _ hx => h.rate _ (hs hx),fun _ hx => h.lower _ (hs hx)⟩

theorem control (h : ∀ t ∈ Icc a b, Below (B t) 0)
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 B t) : ∃ K, Control B a b K := by
  have hs (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 (metric B) t :=
    ((smooth (h t ht)).of_le (by simp)).comp t (hd t ht)
  have hc : ContinuousOn (metric B) (Icc a b) := fun t ht =>
    (hs t ht).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (deriv (metric B)) (Icc a b) := fun t ht =>
    (((hs t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  obtain ⟨c,hc₀,hc₁⟩ := compact_lower isCompact_Icc
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) h
  let K := max (max (max 1 M) R) (1/c)
  have he : 1 ≤ K ∧ M ≤ K ∧ R ≤ K ∧ 1/c ≤ K := by unfold K; grind
  refine ⟨K,he.1,h,fun t ht => (hs t ht).differentiableAt (by simp),
    fun t ht => (hM t ht).trans he.2.1,fun t ht => (hR t ht).trans he.2.2.1,?_⟩
  intro t ht x
  apply le_trans _ (mul_le_mul_of_nonneg_right he.2.2.2 (nonnegative (h t ht) x))
  rw [one_div,le_inv_mul_iff₀ hc₀]
  exact hc₁ t ht x

def decay (K : ℝ) := 1/(8*K)
def gain (K : ℝ) := 4*K^3

theorem decay_pos (hk : 0 < K) : 0 < decay K := by unfold decay; positivity
theorem gain_pos (hk : 0 < K) : 0 < gain K := by unfold gain; positivity

theorem bilinear (hm : ‖M‖ ≤ K) (x y : Vec n) :
    |⟪x,M y⟫| ≤ K * ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm x (M y)).trans
    ((mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hm y) (norm_nonneg _)).trans_eq (by ring))


theorem quadratic (he : 0 < e) (hk : 1 ≤ K) (ht : e*(K+2*K*K) ≤ 1/4)
    {p u v F : ℝ} (hv : v ≤ K*u^2)
    (hb : e*p ≤ -u^2 + e*(K*u^2+2*K*u*(K*u+F))) :
    e*p ≤ -(4*decay K)*v + 2*decay K*(4*K^2*e*F)^2 := by
  have hp := one_pos.trans_le hk
  have hl : 4*decay K*v ≤ u^2/2 := by
    unfold decay; field_simp; linarith only [hv]
  have hs : 4*(K*e*F)^2 ≤ 2*decay K*(4*K^2*e*F)^2 := by
    unfold decay; field_simp; nlinarith
  linarith only [hl,hs,hb,mul_le_mul_of_nonneg_right ht (sq_nonneg u),
    sq_nonneg (u/2-2*K*e*F)]

theorem scaled_pair {p : ℝ} (hd : |d| = 1) (h : |p| ≤ F) : d*p ≤ F := by
  apply (le_abs_self _).trans
  rwa [abs_mul,hd,one_mul]

theorem energy_slope (h : Control B a b K) (ht : t ∈ Icc a b)
    (he : 0 < e) (hd : |d| = 1) (hs : e*(K+2*K*K) ≤ 1/4)
    (hy : ‖y‖ ≤ K*‖f t‖ + F)
    (hx : HasDerivWithinAt f ((d/e) • B t (f t) + y) (Icc a b) t) :
    ∃ p, HasDerivWithinAt (fun x => energy (metric B x) (f x)) p (Icc a b) t ∧
      e*d*p ≤ -(4*decay K)*energy (metric B t) (f t) + 2*decay K*(4*K^2*e*F)^2 := by
  have hh := (h.diff t ht).hasDerivAt.hasDerivWithinAt
    (s := Icc a b)
  let x := f t
  let H := metric B t
  refine ⟨_,hx.inner ℝ (hh.clm_apply hx),?_⟩
  rw [mul_assoc e d]
  apply quadratic he h.large hs
    ((energy_le H x).trans (mul_le_mul_of_nonneg_right (h.bound t ht) (sq_nonneg _)))
  simp only [map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_right,
    real_inner_smul_left]
  have h₁ := scaled_pair hd (bilinear (h.rate t ht) x x)
  have h₂ := scaled_pair hd (bilinear (h.bound t ht) x y)
  have h₃ := scaled_pair hd (bilinear (h.bound t ht) y x)
  have h₄ := mul_le_mul_of_nonneg_left hy (mul_nonneg h.pos.le (norm_nonneg x))
  have hb := balance (h.stable t ht) x
  have heq : e*d*(d/e) = 1 := by
    rw [← mul_div_assoc,mul_assoc,← sq,← sq_abs,hd,one_pow,mul_one,div_self he.ne']
  have he' : e*d*(d/e) * (⟪B t x,H x⟫ + ⟪x,H (B t x)⟫) = -‖x‖^2 := by
    rw [heq,one_mul]; exact hb
  dsimp only [x,H] at h₁ h₂ h₃ h₄ he' ⊢
  unfold metric at *
  linarith only [he',mul_le_mul_of_nonneg_left h₁ he.le,mul_le_mul_of_nonneg_left h₂ he.le,
    mul_le_mul_of_nonneg_left h₃ he.le,mul_le_mul_of_nonneg_left h₄ he.le]


end Lyapunov
end ReturnLaws
