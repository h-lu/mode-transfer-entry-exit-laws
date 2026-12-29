module

public import Statement
public import Proofs.GradeEndLine
public import Proofs.LeaderAffine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Lifting the normalized end line to the physical spectral subspace -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t h ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

theorem top_eigen {A : Op n} {z : Line g} {p : ℝ} (hg : g ≤ n)
    (hb : blockPart g A = A) (he : EigenLine (groupBlock g A) p z.r z.l) :
    EigenLine A p (insertAt n g 0 z.r) (z.l.comp (extractAt g n 0)) := by
  refine ⟨?_,?_,?_⟩
  · apply vec_eq (g := g)
    · rw [fst_block hg hb,fst_insert hg,map_smul,fst_insert hg,he.1]
    rw [snd_block hg hb,snd_upper hg,map_zero,map_smul,snd_upper hg,smul_zero]
  · apply ContinuousLinearMap.ext
    intro w
    change z.l (fstC g n (A w)) = p * z.l (fstC g n w)
    rw [fst_block hg hb]
    exact DFunLike.congr_fun he.2.1 _
  change z.l (fstC g n (insertAt n g 0 z.r)) = 1
  rw [fst_insert hg,he.2.2]

theorem EndLine.physical (h : G.EndLine ξ x (G.ends ξ x)) (hs : G.Split ξ x)
    (hg : g ≤ n) :
    EigenLine (G.A ξ 0 x) (G.lam ξ x) (G.column ξ x) (G.row ξ x) := by
  have he := top_eigen (z := G.ends ξ x) hg hs.2.2 h.2.1
  have hh := he.of_chart (b := 0) (r := 1) (A := G.A ξ 0 x) hs.2.1
    (by rw [op_zero_smul,sub_zero,one_smul]; rfl)
  rw [one_mul,zero_add] at hh
  exact hh

end Graded
end ReturnLaws
