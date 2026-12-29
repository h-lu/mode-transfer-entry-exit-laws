module

public import Statement
public import Proofs.DuoChart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Block diagonal form and the observable real companion block -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

theorem block_of_invariant (hg : g ≤ n)
    (hf : ∀ x, fstC g n x = 0 → fstC g n (H x) = 0)
    (hs : ∀ x, sndC g n x = 0 → sndC g n (H x) = 0) : blockPart g H = H := by
  apply ContinuousLinearMap.ext
  intro v
  rw [blockPart,complement]
  change fuse n g (fstC g n (H (insertAt n g 0 (fstC g n v))))
    (sndC g n (H (insertAt n (n-g) g (sndC g n v)))) = H v
  apply vec_eq (g := g)
  · rw [fst_fuse hg]
    conv_rhs => rw [← fuse_split g v,fuse,map_add,map_add,hf _ (fst_lower hg _),add_zero]
  · rw [snd_fuse hg]
    conv_rhs => rw [← fuse_split g v,fuse,map_add,map_add,hs _ (snd_upper hg _),zero_add]

theorem companion_zero (z : ℂ) (v : Vec 2) :
    coordinate 0 (companion z v) = coordinate 1 v := by
  change companion z v 0 = v 1
  rw [mat_apply]
  simp [companion,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem companion_one (z : ℂ) (v : Vec 2) :
    coordinate 1 (companion z v) =
      -Complex.normSq z * coordinate 0 v + 2*z.re * coordinate 1 v := by
  change companion z v 1 = -Complex.normSq z * v 0 + 2*z.re * v 1
  rw [mat_apply]
  simp [companion,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem acts (hx : aeval A (quadratic z) x = 0) :
    observe A p 2 (A x) = companion z (observe A p 2 x) := by
  have he := congrArg p hx
  simp only [companion_formula,map_add,map_sub,map_mul,aeval_C,aeval_X,
    Algebra.algebraMap_eq_smul_one,sq,add_apply,sub_apply,mul_apply_eq_comp,smul_apply,
    one_apply_eq_self,map_smul,map_zero,smul_eq_mul] at he
  have h₀ : coordinate 0 (observe A p 2 x) = p x := by rw [observed]; simp
  have h₁ : coordinate 1 (observe A p 2 x) = p (A x) := by rw [observed]; simp
  ext j
  change coordinate j (observe A p 2 (A x)) = coordinate j (companion z (observe A p 2 x))
  fin_cases j
  · change coordinate 0 _ = coordinate 0 _
    rw [companion_zero,h₁,observed]
    simp
  · change coordinate 1 _ = coordinate 1 _
    rw [companion_one,h₀,h₁,observed]
    simp
    linarith

namespace Chart
variable (h : Chart A p z R)
include h

theorem diagonal : blockPart 2 (chart A p z R * A * (chart A p z R).inverse) =
    chart A p z R * A * (chart A p z R).inverse := by
  apply block_of_invariant h.size'
  · exact fun x hx => h.fst_invariant (x := (chart A p z R).inverse x) (by rw [h.inv,hx])
  · exact fun x hx => h.snd_invariant (x := (chart A p z R).inverse x) (by rw [h.inv,hx])

theorem head : groupBlock 2 (chart A p z R * A * (chart A p z R).inverse) = companion z := by
  apply ContinuousLinearMap.ext
  intro v
  let y := (chart A p z R).inverse (insertAt n 2 0 v)
  have hv : observe A p 2 (aeval A R y) = v := by
    rw [← h.fst]; unfold y; rw [h.inv,fst_insert h.size']
  have he := aeval_swap A R X
  rw [aeval_X] at he
  change fstC 2 n (chart A p z R (A y)) = _
  rw [h.fst,show aeval A R (A y) = A (aeval A R y) from DFunLike.congr_fun he y,
    acts (x := aeval A R y) (p := p) (z := z) (DFunLike.congr_fun h.kills y),hv]
end Chart

end Duo
end ReturnLaws
