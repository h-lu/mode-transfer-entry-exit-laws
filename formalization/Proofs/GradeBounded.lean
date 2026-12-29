module

public import Statement
public import Proofs.GradeCosts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Polynomial control and the nonnegative lower limit of the true loss -/

theorem Reduction.Valid.restrict {n g J : ℕ} {A : ℝ → ℝ → Op n} {R : ℝ → Op n}
    {a b u v e : ℝ} (h : Reduction.Valid g A R J a b e) (hi : Icc u v ⊆ Icc a b) :
    Reduction.Valid g A R J u v e := by
  refine ⟨fun j hj => ?_,fun j hj x hx => h.2 _ hj _ (hi hx)⟩
  obtain ⟨⟨U,ho,hu,hd⟩,hp⟩ := h.1 _ hj
  exact ⟨⟨U,ho,fun _ hx => hu ⟨hx.1,hi hx.2⟩,hd⟩,fun _ hx => hp _ (hi hx)⟩

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
variable {π₀ π₁ : Args q}
open Lyapunov
namespace Corridor
variable (hc : G.Corridor k a b h R₀ C₀ M C S)
include hc

theorem test_bound (he : G.Ends a b h u v) (T : Op n) :
    |G.test S.ξ u v T| ≤ M^2 * ‖T‖ := by
  obtain ⟨hu,hv⟩ := hc.sections _ _ he
  rw [test,← Real.norm_eq_abs]
  have hh := ((G.row S.ξ v).le_of_opNorm_le hv.row _).trans (mul_le_mul_of_nonneg_left
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu.col (norm_nonneg _))) hc.pos.le)
  exact hh.trans_eq (by ring)

theorem tested_bound (he : G.Ends a b h u v) (hh : 0 < h) :
    |G.tested k R₀ C₀ S u v| ≤ M^2 * price k M C S * (1/S.e^(k-1)) := by
  have ht := hc.physical_bound _ (he.sub (left_mem_Icc.mpr (he.lt hh).le)) _ ⟨(he.lt hh).le,he.2.2⟩
  have hn := (hc.test_bound he _).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg M))
  rw [tested,abs_div,abs_of_pos (pow_pos hc.alpha _),← mul_div_assoc,mul_one]
  exact div_le_div₀ ((abs_nonneg _).trans hn) hn (pow_pos hc.phys.tiny.eps _)
    (pow_le_pow_left₀ hc.phys.tiny.eps.le hc.phys.tiny.e_alpha _)

end Corridor

/-- Physical uniform estimates with an explicit, finite, real error tolerance. -/
theorem physical_estimates (hh : 0 < h) (hr : ScaleRange k ζ L) (hm : 0 < M) (hc : 0 < C)
    (hC : ∀ᶠ S in G.scales k ζ L, G.Corridor k a b h R₀ C₀ M C S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ tol : ℝ, 0 < tol → G.Uniform k a b h ζ L fun S u v =>
      Reduction.Valid g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) u v S.e ∧
      Evolves (G.A S.ξ S.e) S.e u v ∧ G.Lines S.ξ u v ∧ G.test S.ξ u v (G.Tstar S.ξ u v) = 1 ∧
      (OnPairs u v fun s t => ‖G.Vplus k R₀ C₀ S t s‖ ≤ S.e^(-A)) ∧
      ↑(-tol) ≤ loss S.η (G.tested k R₀ C₀ S u v) := by
  have hp := price_poly G k ζ L hm hc
  obtain ⟨A,hA,hf⟩ := hp.rpow
  refine ⟨A,hA,fun tol ht => uniform_iff.mpr ?_⟩
  have hq := ((PolyCost.const (sq_nonneg M)).mul hp).mul (PolyCost.inv (k-1))
  filter_upwards [hC,hf,hq.loss_lower (tol := tol) hr ht] with S hS hw hl u v he
  obtain ⟨hu,hv⟩ := hS.sections _ _ he
  refine ⟨hS.phys.valid.restrict he.sub,hS.phys.evolves.restrict he.sub,
    ⟨hu.valid,hv.valid⟩,Ends.test_id hu.valid hv.valid hu.split hv.split hS.dim,?_,
    hl _ (hS.tested_bound he hh)⟩
  intro s hs t ht
  exact (hS.physical_bound _ (he.sub hs) _ ⟨ht.1,ht.2.trans hv.mem.2⟩).trans hw

end Graded
end ReturnLaws
