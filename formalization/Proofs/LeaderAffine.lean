module

public import Statement
public import Proofs.LeaderChoice
public import Proofs.GradeDiagonal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Algebraic multiplicity and eigendata under a positive affine spectral change -/

open Polynomial
variable {n : ℕ} {A B T U : Op n} {z : ℂ} {r b l : ℝ} {p : Vec n} {w : Row n}

theorem eval_affine (h : cp (A - b • 1) = cp (r • B)) (z : ℂ) :
    (cp A).eval (b+r*z) = (r:ℂ)^n * (cp B).eval z := by
  have he := congrArg (eval (r*z)) h
  simp only [show ∀ M : Op n, cp M = (complexMat M).charpoly from fun _ => rfl,
    Matrix.eval_charpoly,complexMat_sub,complexMat_smul,complexMat_one,
    Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] at he ⊢
  rw [show (b+r*z) • (1 : Matrix (Fin n) (Fin n) ℂ) - complexMat A =
    (r*z) • 1 - (complexMat A - (b:ℂ) • 1) by rw [add_smul]; abel,he,
    ← smul_smul,← smul_sub,Matrix.det_smul,Fintype.card_fin]

theorem Leader.affine (hl : Leader B l 0) (hr : 0 < r)
    (h : cp (A - b • 1) = cp (r • B)) : Leader A (b+r*l) 0 := by
  have hp := Complex.ofReal_ne_zero.mpr hr.ne'
  have hm (P : Op n) : cp P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hv : IsRoot (cp A) (↑(b+r*l)) := by
    rw [IsRoot,Complex.ofReal_add,Complex.ofReal_mul,eval_affine h,hl.root,mul_zero]
  constructor
  · have hh := (rootMultiplicity_pos (hm _)).mpr hv
    by_contra hn
    have hz := ((one_lt_rootMultiplicity_iff_isRoot (hm A)).mp
      (show 1 < (cp A).rootMultiplicity (↑(b+r*l)) by omega)).2
    have hd := ((cp A).hasDerivAt ((b:ℂ) + r*l)).comp (l:ℂ)
      (((hasDerivAt_id' (l:ℂ)).const_mul (r:ℂ)).const_add (b:ℂ))
    have he := ((cp B).hasDerivAt (l:ℂ)).const_mul ((r:ℂ)^n)
    have he' := hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall (eval_affine h)))
    rw [IsRoot,Complex.ofReal_add,Complex.ofReal_mul] at hz
    rw [hz,zero_mul] at he'
    have hl' := (one_lt_rootMultiplicity_iff_isRoot (hm B)).mpr
      (show IsRoot (cp B) (l:ℂ) ∧ IsRoot (derivative (cp B)) (l:ℂ) from
        ⟨hl.root,(mul_eq_zero.mp he'.symm).resolve_left (pow_ne_zero _ hp)⟩)
    exact (lt_irrefl 1) (hl.1 ▸ hl')
  intro z hz hn
  let y := (z-b)/r
  have he : (b:ℂ)+r*y = z := by rw [show y = (z-b)/r from rfl,mul_div_cancel₀ _ hp,add_sub_cancel]
  have hy : (cp B).eval y = 0 := by
    have hh := eval_affine h y
    rw [he,hz] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hp)
  have hn' : y ≠ (l:ℂ) := by
    intro ht
    exact hn (by rw [← he,ht,Complex.ofReal_add,Complex.ofReal_mul])
  have hh := hl.2 y hy hn'
  rw [← he,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,sub_zero]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by simpa using hh) hr) _


theorem EigenLine.of_chart (h : EigenLine B l p w)
    (hi : InversePair T U) (he : U * (A - b • 1) * T = r • B) :
    EigenLine A (b+r*l) (T p) (w.comp U) := by
  have h₁ := congrArg (fun V : Op n => T * V) he
  simp only [← mul_assoc,hi.1,one_mul,op_mul_smul] at h₁
  have h₂ := congrArg (fun V : Op n => V * U) he
  simp only [mul_assoc,hi.1,mul_one,op_smul_mul] at h₂
  refine ⟨?_,?_,?_⟩
  · have hp := DFunLike.congr_fun h₁ p
    simp only [mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,h.1,map_smul] at hp
    rw [sub_eq_iff_eq_add.mp hp,add_smul,smul_smul,add_comm]
  · apply ContinuousLinearMap.ext
    intro x
    have hx := congrArg w (DFunLike.congr_fun h₂ x)
    have hw : w (B (U x)) = l * w (U x) := DFunLike.congr_fun h.2.1 _
    simp only [mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,
      hw,smul_eq_mul] at hx
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
    linarith only [hx]
  rw [ContinuousLinearMap.comp_apply,← mul_apply_eq_comp,hi.2,one_apply_eq_self,h.2.2]

theorem Leader.of_chart (h : Leader B l 0) (hr : 0 < r)
    (hi : InversePair T U) (he : U * (A - b • 1) * T = r • B) :
    Leader A (b+r*l) 0 := h.affine hr (by rw [← he,hi.similar])

end ReturnLaws
