module

public import Statement
public import Proofs.GradeCore
public import Proofs.ActionGlobal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A single whole-line bound for the moving abscissa density -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem Short.whole (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∃ C > 0, ∀ S, G.ScaleOK k ζ L S →
      Integrable (G.density k S) ∧ (∫ t, |G.density k S t|) ≤ C := by
  obtain ⟨γ,_,M,hM,δ,hδ,hf⟩ := hs.far
  obtain ⟨R,hu⟩ := (reach k L hδ).exists
  obtain ⟨C,hC,hc⟩ := hs.density_bound hr R
  have hp := hu.pos
  have hL := hr.mult
  have hA : 0 ≤ M*(L^k + L^k) := by positivity
  refine ⟨C*(2*R)+2*(M*(L^k+L^k)/R),by positivity,?_⟩
  intro S hS
  have he := Action.global_bound (hs.density_cont S) hu.1 hA
    (fun _ ht => hf.density hs hδ hM hu hr hS ht)
  exact ⟨he.1,he.2.1.trans
    (add_le_add_left (Action.core_bound hp.le (hc S hS)) _)⟩

def IntegralEstimate (f : ℝ → ℝ) (a b I C tol : ℝ) :=
  (∫ t in a..b, |f t|) ≤ C ∧ |(∫ t in a..b, f t) - I| ≤ tol

theorem IntegralEstimate.mono {f : ℝ → ℝ} (he : IntegralEstimate f a b x C tol)
    (hc : C ≤ K) (ht : tol ≤ r) : IntegralEstimate f a b x K r :=
  ⟨he.1.trans hc,he.2.trans ht⟩


theorem IntegralEstimate.add {f w : ℝ → ℝ} (he : IntegralEstimate f a b x C tol)
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b) (hw : IntervalIntegrable w volume a b)
    (hh : (∫ t in a..b, |w t|) ≤ r) :
    IntegralEstimate (fun t => f t + w t) a b x (C+r) (tol+r) := by
  constructor
  · apply (intervalIntegral.integral_mono_on hab (hi.add hw).abs (hi.abs.add hw.abs)
      (fun t _ => abs_add_le _ _)).trans
    rw [intervalIntegral.integral_add hi.abs hw.abs]
    exact add_le_add he.1 hh
  rw [intervalIntegral.integral_add hi hw,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add he.2
    ((intervalIntegral.abs_integral_le_integral_abs hab).trans hh))

theorem small_bump (G : Graded n g q) (hr : ScaleRange k ζ L) (hR : 0 < R) (C : ℝ)
    (ht : 0 < tol) : ∀ᶠ S in G.scales k ζ L, ∀ a b, a < -R → R < b →
      (∫ t in a..b, |bump g R C S.η t|) ≤ tol := by
  have he := ((allowance_limit g).comp (Short.eta G hr)).const_mul (2*R*|C|)
  rw [mul_zero] at he
  filter_upwards [G.scale_ok k ζ L,he.eventually (gt_mem_nhds ht),
    (logScale_tendsto.comp (Short.eta G hr)).eventually (eventually_gt_atTop 0)]
    with S hS hh hl a b ha hb
  have hv := allowance_pos g hS.eta_pos hl
  have heq (t : ℝ) : |bump g R C S.η t| = bump g R |C| S.η t := by
    unfold bump
    split
    · exact (abs_mul _ _).trans (congrArg (|C| * ·) (abs_of_pos hv))
    rw [abs_zero]
  simp_rw [heq]
  rw [bump_integral g hR ha hb]
  exact hh.le

theorem physical_estimate {F f old : ℝ → ℝ}
    (ha : 0 < S.α) (G : Graded n g q) (huv : u ≤ v)
    (hi : IntervalIntegrable f volume u v)
    (hf : ∀ x ∈ Icc u v, f x - old x = S.α * F (S.t G.c x))
    (he : IntegralEstimate F (S.t G.c u) (S.t G.c v) x C tol) :
    Growth f old u v S.α x C tol := by
  have h₁ : (∫ y in u..v, f y - old y) =
      S.α^2 * (∫ t in S.t G.c u..S.t G.c v, F t) := by
    rw [← scaled_integral G ha]
    exact intervalIntegral.integral_congr fun y hy => hf _ (by rwa [uIcc_of_le huv] at hy)
  have h₂ : (∫ y in u..v, |f y - old y|) =
      S.α^2 * (∫ t in S.t G.c u..S.t G.c v, |F t|) := by
    rw [← scaled_integral G ha]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le huv] at hy
    dsimp only
    rw [hf y hy,abs_mul,abs_of_pos ha]
  refine ⟨hi,?_,?_⟩
  · rw [h₁,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm tol]
    exact mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)
  rw [h₂,mul_comm C]
  exact mul_le_mul_of_nonneg_left he.1 (sq_nonneg _)

end Graded
end ReturnLaws
