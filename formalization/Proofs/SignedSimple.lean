module

public import Statement
public import Proofs.SignedPolynomial
public import Proofs.BranchMultiplicity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strict real leadership and multiplicities off the real axis -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem root (t : ℝ) : (cp (G.circle m t)).eval (G.leading m t) = 0 := by
  rw [hc.polynomial,(hc.rightmost_sel t).1.2.1,sub_self]

theorem conjugate (t : ℝ) : (cp (G.circle m t)).eval (conj (G.leading m t)) = 0 := by
  rw [hc.polynomial_eq,eval_equation,product_conj]
  rw [hc.leading_sel,(Branch.top G.dim_pos _ _).root,Complex.conj_ofReal,sub_self]

theorem strict_below (t : ℝ) (w : ℂ) (hw : (cp (G.circle m t)).eval w = 0)
    (h₁ : w ≠ G.leading m t) (h₂ : w ≠ conj (G.leading m t)) :
    w.re < (G.leading m t).re := by
  rw [hc.polynomial,sub_eq_zero] at hw
  have h := (hc.rightmost_sel t).1
  refine (h.2.2 w hw).lt_of_ne ?_
  intro he
  exact (Branch.tie (d := Branch.line G.slopes t) G.dim_pos
    (Complex.ofReal_ne_zero.mpr hc.corner_ne) hw h.2.1 he).elim h₁ h₂

theorem counts (ht : 0 < (G.leading m t).im) :
    (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 1 ∧
    (cp (G.circle m t)).rootMultiplicity (conj (G.leading m t)) = 1 := by
  have h₁ := hc.root t
  have h₂ := hc.conjugate t
  rw [hc.polynomial_eq,eval_equation,sub_eq_zero] at h₁ h₂
  have hn := Complex.ofReal_ne_zero.mpr hc.corner_ne
  rw [hc.polynomial_eq]
  exact ⟨Branch.simple G.dim_pos h₁ (Branch.nonreal G.dim_pos (h₁.trans_ne hn) ht.ne'),
    Branch.simple G.dim_pos h₂ (Branch.nonreal G.dim_pos (h₂.trans_ne hn)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr ht.ne'))⟩

theorem strict_real (hi : (G.leading m t).im = 0) (w : ℂ)
    (hw : (cp (G.circle m t)).eval w = 0) (hne : w ≠ G.leading m t) :
    w.re < (G.leading m t).re :=
  hc.strict_below t w hw hne (by rwa [Complex.conj_eq_iff_im.mpr hi])

theorem real_leader (hi : (G.leading m t).im = 0)
    (hm : (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 1) :
    Leader (G.circle m t) (G.leading m t).re 0 := by
  have he : ((G.leading m t).re:ℂ) = G.leading m t := Complex.ext rfl hi.symm
  unfold Leader
  rw [he,sub_zero]
  exact ⟨hm,hc.strict_real hi⟩

theorem positive_leader (hp : 0 < G.corner m) (t : ℝ) :
    G.leading m t = ↑(G.positive m t) ∧ Leader (G.circle m t) (G.positive m t) 0 := by
  have he : G.leading m t = ↑(G.positive m t) := by
    rw [hc.leading_sel,hc.positive_sel,abs_of_pos hp]
  have hh : (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 1 := by
    rw [hc.polynomial_eq,hc.leading_sel]
    exact Branch.simple G.dim_pos (Branch.top G.dim_pos _ _).root
      (slope_ne G.dim_pos _ (Complex.mem_slitPlane_iff.mpr (.inl hp)))
  have hu := hc.real_leader (by rw [he,Complex.ofReal_im]) hh
  rw [he,Complex.ofReal_re] at hu
  exact ⟨he,hu⟩

end Chain

end Graded
end ReturnLaws
