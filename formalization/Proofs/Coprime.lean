module

public import Statement
public import Proofs.Split

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Intertwiners of the separated blocks -/

set_option synthInstance.maxHeartbeats 160000
open Polynomial
variable {n d m g : ℕ}

theorem cp_eval (A : Op n) (z : ℂ) :
    (cp A).eval z = aeval z (mat A).charpoly := by
  rw [cp,Matrix.charpoly_map,eval_map,aeval_def]

theorem Separated.coprime {H : Op n} (h : Separated g H) :
    IsCoprime (mat (groupBlock g H)).charpoly (mat (lowerBlock g H)).charpoly := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
  intro z
  rw [← cp_eval,← cp_eval]
  by_cases hu : (cp (groupBlock g H)).eval z = 0
  · exact Or.inr fun hd => lt_irrefl z.re (h z hu z hd)
  · exact Or.inl hu

theorem op_cayley (A : Op n) : aeval A (mat A).charpoly = 0 := by
  apply mat_injective
  rw [mat_zero]
  unfold mat
  rw [← aeval_algHom_apply,Matrix.aeval_self_charpoly]

theorem intertwine_poly {A : Op n} {B : Op d}
    (Z : Vec d →L[ℝ] Vec n) (h : ∀ v, A (Z v) = Z (B v)) (p : ℝ[X]) (v : Vec d) :
    (aeval A p) (Z v) = Z ((aeval B p) v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp,hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc,map_mul (aeval A),map_mul (aeval B),aeval_X,aeval_X]
    exact (congrArg (aeval A (C a * X ^ k)) (h v)).trans (ih _)


theorem intertwine_zero {A : Op n} {B : Op d}
    (hcop : IsCoprime (mat A).charpoly (mat B).charpoly)
    (Z : Vec d →L[ℝ] Vec n) (h : ∀ v, A (Z v) = Z (B v)) (v : Vec d) :
    Z v = 0 := by
  obtain ⟨p,q,hpq⟩ := hcop
  have he := congrArg (aeval A) hpq
  rw [map_add,map_mul,map_mul,op_cayley,mul_zero,zero_add,map_one] at he
  have hz := intertwine_poly Z h (mat B).charpoly v
  rw [op_cayley,zero_apply,map_zero] at hz
  calc
    Z v = (aeval A q * aeval A (mat B).charpoly) (Z v) := by rw [he]; rfl
    _ = 0 := by rw [mul_apply_eq_comp, hz, map_zero]

theorem corner_zero (H Y : Op n)
    (I : Vec d →L[ℝ] Vec n) (E : Vec n →L[ℝ] Vec d)
    (J : Vec m →L[ℝ] Vec n) (F : Vec n →L[ℝ] Vec m)
    (hcop : IsCoprime (mat ((E.comp H).comp I)).charpoly
        (mat ((F.comp H).comp J)).charpoly)
    (hY : I.comp E * Y = Y * J.comp F)
    (hW : I.comp E * (H*Y - Y*H) * J.comp F = 0)
    (hJ : ∀ v, F (J v) = v) (hI : ∀ v, E (I v) = v) :
    I.comp E * Y * J.comp F = 0 := by
  have hY' (v : Vec n) : I (E (Y v)) = Y (J (F v)) :=
    DFunLike.congr_fun hY v
  have hz (v : Vec m) : E (H (I (E (Y (J v))))) = E (Y (J (F (H (J v))))) := by
    have he := congrArg E (DFunLike.congr_fun hW (J v))
    simp only [mul_apply_eq_comp,ContinuousLinearMap.comp_apply,hJ,sub_apply,
      zero_apply,hI,map_sub,map_zero] at he
    rw [hY', hJ, ← hY', hI]
    exact sub_eq_zero.mp he
  ext v i
  change I (E (Y (J (F v)))) i = 0
  have h := intertwine_zero hcop ((E.comp Y).comp J) hz (F v)
  change E (Y (J (F v))) = 0 at h
  rw [h,map_zero]
  rfl


/-- The homogeneous off-diagonal commutator equations have trivial kernel,
including when the complementary space is zero-dimensional. -/
theorem Separated.homogeneous {H Y : Op n} (h : Separated g H) (hg : g ≤ n)
    (hY : blockPart g Y = 0) (hW : blockPart g (H*Y-Y*H) = H*Y-Y*H) :
    Y = 0 := by
  let P := headProj n g
  let Q := 1-P
  have h₁ : P * Y = Y * Q := off_comm hY
  have h₂ : Q * Y = Y * P := by
    change (1-P) * Y = _
    change P * Y = Y * (1-P) at h₁
    rw [mul_sub,mul_one] at h₁
    rw [sub_mul,one_mul,h₁,sub_sub_cancel]
  have h₃ : P * (H*Y-Y*H) * Q = 0 := by
    rw [show P * _ = _ from block_comm hW,mul_assoc, show P * Q = 0 from head_tail n g,mul_zero]
  have h₄ : Q * (H*Y-Y*H) * P = 0 := by
    rw [mul_assoc, ← show P * _ = _ from block_comm hW, ← mul_assoc,
      show Q * P = 0 from tail_head n g,zero_mul]
  let I := insertAt n g 0
  let E := extractAt g n 0
  let J := insertAt n (n-g) g
  let F := extractAt (n-g) n g
  have hQ : Q = J.comp F := complement n g
  have hI (v) : E (I v) = v := extract_insert (by omega) v
  have hJ (v) : F (J v) = v := extract_insert (by omega) v
  have h₅ : P * Y * Q = 0 := by
    rw [hQ] at h₁ h₃ ⊢
    exact corner_zero H Y I E J F h.coprime h₁ h₃ hJ hI
  have h₆ : Q * Y * P = 0 := by
    rw [hQ] at h₂ h₄ ⊢
    exact corner_zero H Y J F I E h.coprime.symm h₂ h₄ hI hJ
  exact (split_all g Y).trans (by rw [hY,h₅,h₆,zero_add,zero_add])

end ReturnLaws

