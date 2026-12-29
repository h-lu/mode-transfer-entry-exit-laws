module

public import Statement
public import Proofs.Hurwitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Moving one eigenvalue by its normalized projection -/

set_option synthInstance.maxHeartbeats 160000
variable {n : ℕ} {A B H : Op n} {z : ℂ} {s t r l : ℝ}
variable {v : Vec n} {w : Row n}
open Polynomial

theorem sum_axis (v : Vec n) : ∑ i, v i • axis i = v := by
  ext j
  simp [axis,Pi.single_apply]

theorem det_rank_one (v : Vec n) (w : Row n) (t : ℝ) :
    (mat (1 + t • outer v w)).det = 1+t*w v := by
  let P : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => t*v i)
  let Q : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => w (axis j))
  have he : mat (t • outer v w) = P*Q := by
    ext i j
    simp [mat_entry,P,Q,Matrix.mul_apply,outer]
    ring
  have hh : (Q*P) 0 0 = t*w v := by
    calc
      _ = ∑ i, t * (v i * w (axis i)) := by
        rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro i _
        simp only [P,Q,Matrix.of_apply]; ring
      _ = _ := by
        rw [← Finset.mul_sum]
        conv_rhs => rw [← sum_axis v]
        simp [map_sum]
  rw [mat_add,mat_one,he,Matrix.det_one_add_mul_comm,Matrix.det_fin_one,Matrix.add_apply,hh]
  simp

theorem EigenLine.rank_eq (h : EigenLine A l v w) (t : ℝ) (ht : t ≠ l) :
    (mat (A - outer v w)).charpoly.eval t * (t-l) =
      (mat A).charpoly.eval t * (t-l+1) := by
  have hp : (t • (1:Op n)-A) * (1+(t-l)⁻¹ • outer v w) =
      t • 1-(A-outer v w) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,add_apply,sub_apply,smul_apply,outer,
      ContinuousLinearMap.smulRight_apply,show (1:Op n) = ContinuousLinearMap.id ℝ (Vec n) by rfl,
      ContinuousLinearMap.id_apply,map_add,map_smul,h.1]
    have he : t*(t-l)⁻¹-l*(t-l)⁻¹ = 1 := by
      rw [← sub_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ht)]
    module_nf
    rw [← sub_mul,he,one_mul]
  have hh := congrArg mat hp
  simp only [mat_mul,mat_sub,mat_smul,mat_one,mat_add] at hh
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    mat_sub,← hh,Matrix.det_mul]
  have hd := det_rank_one v w (t-l)⁻¹
  rw [mat_add,mat_one,mat_smul,h.2.2] at hd
  rw [hd]
  have hn := sub_ne_zero.mpr ht
  field_simp

theorem EigenLine.shift_cp (h : EigenLine A l v w) :
    cp (A-outer v w) * (X-C (l:ℂ)) = cp A * (X-C ((l:ℂ)-1)) := by
  have hh : (mat (A-outer v w)).charpoly * (X-C l) = (mat A).charpoly * (X-C (l-1)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite l).mono
    intro t ht
    simp only [Set.mem_ofPred_eq,eval_mul,eval_sub,eval_X,eval_C,sub_sub_eq_add_sub]
    rw [h.rank_eq _ (ne_of_gt ht)]
    ring
  have he := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hh
  rw [cp,cp,Matrix.charpoly_map,Matrix.charpoly_map]
  simpa using he

theorem Leader.shift_nonzero (h : Leader A l 0) (hv : EigenLine A l v w) :
    (cp (A-outer v w)).eval (l:ℂ) ≠ 0 := by
  have hn (B : Op n) : cp B ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hh := congrArg (rootMultiplicity (l:ℂ)) hv.shift_cp
  rw [rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),
    rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),h.1,
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C,ite_eq_left rfl,
    ite_eq_right (show (l:ℂ) ≠ l-1 by intro he; apply one_ne_zero (α := ℂ); linear_combination he)] at hh
  intro he
  have hp := (rootMultiplicity_pos (hn (A-outer v w))).mpr (show IsRoot _ _ from he)
  omega

def damp (A : Op n) (l : ℝ) (v : Vec n) (w : Row n) :=
  A - outer v w - l • 1

theorem Leader.damped (h : Leader A l 0) (hv : EigenLine A l v w) :
    Below (damp A l v w) 0 := by
  intro z hz
  rw [damp,spectral_shift] at hz
  have he := congrArg (eval (z+l)) hv.shift_cp
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  rcases mul_eq_zero.mp he.symm with hu|hu
  · have hn : z+l ≠ (l:ℂ) := by
      intro ht
      rw [ht] at hz
      exact h.shift_nonzero hv hz
    have hh := h.2 _ hu hn
    rw [Complex.add_re,Complex.ofReal_re] at hh
    linarith only [hh]
  · have hh := congrArg Complex.re hu
    simp at hh
    linarith

end ReturnLaws
