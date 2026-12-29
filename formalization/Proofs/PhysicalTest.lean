module

public import Statement
public import Proofs.PhysicalLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact signed change between the two endpoint normalizations -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t h ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

/-- Both scalar factors are signed. Their product is one even when the
physical orientation changes discontinuously with the parameter. -/
structure Alignment (G : Graded n g q) (P : Passage n d 1) (ξ : Vec q) (x M : ℝ) : Prop where
  col : P.r x = G.row ξ x (P.r x) • G.column ξ x
  row : P.l x = P.l x (G.column ξ x) • G.row ξ x
  inv : P.l x (G.column ξ x) * G.row ξ x (P.r x) = 1
  front : |P.l x (G.column ξ x)| ≤ M
  back : |G.row ξ x (P.r x)| ≤ M

theorem align (ha : G.A ξ 0 x = P.A₀ x)
    (hl : Leader (P.A₀ x) (P.lam x) 0) (hp : UnitLine (P.A₀ x) (P.lam x) (P.r x) (P.l x))
    (he : EigenLine (G.A ξ 0 x) (G.lam ξ x) (G.column ξ x) (G.row ξ x))
    (hc : ‖G.column ξ x‖ ≤ M) (hr : ‖G.row ξ x‖ ≤ M) : G.Alignment P ξ x M := by
  have hg : EigenLine (P.A₀ x) (P.lam x) (G.column ξ x) (G.row ξ x) := by
    rw [← ha,Passage.lam,← ha]
    exact he
  have ht := hg.row_eq hl hp.1.2.1
  refine ⟨hg.rigid hl hp.1.1,ht,?_,?_,?_⟩
  · have h₀ : P.l x (P.r x) = P.l x (G.column ξ x) * G.row ξ x (P.r x) :=
      DFunLike.congr_fun ht _
    exact h₀.symm.trans hp.1.2.2
  · have h := congrArg norm (hp.1.rigid hl hg.1)
    rw [norm_smul,hp.2,mul_one,Real.norm_eq_abs] at h
    exact h.ge.trans hc
  · have h := (G.row ξ x).le_of_opNorm_le hr (P.r x)
    rwa [Real.norm_eq_abs,hp.2,mul_one] at h

def orientationFactor (G : Graded n g q) (P : Passage n d 1) (ξ : Vec q) (u v : ℝ) :=
  P.l v (G.column ξ v) * G.row ξ u (P.r u)

theorem Alignment.test (hu : G.Alignment P ξ u M) (hv : G.Alignment P ξ v M) (T : Op n) :
    P.l v (T (P.r u)) = G.orientationFactor P ξ u v * G.test ξ u v T := by
  calc
    _ = (P.l v (G.column ξ v) • G.row ξ v) (T (G.row ξ u (P.r u) • G.column ξ u)) :=
      congrArg₂ (fun (w : Row n) (z : Vec n) => w (T z)) hv.row hu.col
    _ = _ := by
      rw [map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
        orientationFactor,Graded.test,mul_assoc]

theorem Alignment.lower (hu : G.Alignment P ξ u M) (hv : G.Alignment P ξ v M) :
    Comparable (M^2) |G.orientationFactor P ξ u v| 1 := by
  have hm := (abs_nonneg _).trans hu.front
  have h₁ : G.orientationFactor P ξ u v * G.orientationFactor P ξ v u = 1 := by
    rw [orientationFactor,orientationFactor,show ∀ a b c d : ℝ, a*b*(c*d) = (a*d)*(c*b) from by intros; ring,
      hv.inv,hu.inv,mul_one]
  have h₂ : |G.orientationFactor P ξ v u| ≤ M^2 := by
    rw [orientationFactor,abs_mul,sq]
    exact mul_le_mul hu.front hv.back (abs_nonneg _) hm
  refine ⟨one_pos,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    rw [mul_comm,← abs_mul,h₁,abs_one]
  rw [mul_one,orientationFactor,abs_mul,sq]
  exact mul_le_mul hv.front hu.back (abs_nonneg _) hm

end Graded
end ReturnLaws
