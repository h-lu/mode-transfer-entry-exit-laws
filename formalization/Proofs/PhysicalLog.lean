module

public import Statement
public import Proofs.PhysicalCoefficient
public import Proofs.GradePolynomial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The regular factor contributes little compared with the squared spatial scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Passage

theorem coefficient_log (G : Graded n g q) (hr : ScaleRange k ζ L) (j : ℕ)
    (hb : 0 < β) (hB : 0 < B) (hN : 0 < N) (U : ℝ) (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ z : ℝ, z ≠ 0 →
      |z| ≤ B*N*U^2 → |z|⁻¹ ≤ ((1/β)*N*U^2)/S.e^(j+(k-1)) →
      |costReal S.e z| ≤ tol*S.α^2 := by
  have hp := (PolyCost.const (G := G) (by positivity : 0 ≤ B*N*U^2)).small_log hr ht
  have hn := (PolyCost.div (G := G) (by positivity : 0 ≤ (1/β)*N*U^2)
    (j+(k-1))).small_log hr ht
  filter_upwards [G.scale_ok k ζ L,hp,hn] with S hS ha hc z hz hu hv
  have hpos := abs_pos.mpr hz
  have h₁ := ha _ hpos hu
  have h₂ := hc _ (inv_pos.mpr hpos) hv
  rw [Real.log_inv] at h₂
  have hα := hS.pos
  have hh := pow_pos hS.pos 2
  have h₃ : |-(S.η*Real.log |z|)| ≤ tol :=
    abs_le.mpr ⟨neg_le_neg h₁,by rwa [← mul_neg]⟩
  rw [show costReal S.e z = -(S.η*Real.log |z|)*S.α^2 by
        rw [costReal,Scale.η]; field_simp,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right h₃ hh.le

theorem cut_cost (hs : Tiny S) {p T : ℝ} (hp : p ≠ 0) (hT : T ≠ 0)
    (P : Passage n d 1) (f : ℝ → ℝ) :
    costReal S.e (P.retune f S.e (p*T)) =
      costReal S.e p + S.α^2 * (-S.η * Real.log |T|) +
        P.cutShift (P.rate S.e) - P.cutShift f := by
  have he := hs.eps
  have ha := hs.pos
  rw [retune_cost he (mul_ne_zero hp hT),costReal,costReal,
    abs_mul,Real.log_mul (abs_ne_zero.mpr hp) (abs_ne_zero.mpr hT),Scale.η]
  field_simp
  ring

end Graded
end ReturnLaws
