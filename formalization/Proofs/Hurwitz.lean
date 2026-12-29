module

public import Statement
public import Proofs.SpectralOpen
public import Proofs.Blocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Spectral transformations used in the Lyapunov equation -/

set_option synthInstance.maxHeartbeats 160000
variable {n : ℕ} {A B H : Op n} {z : ℂ} {s t r l : ℝ}


theorem mat_sub (A B : Op n) : mat (A-B) = mat A - mat B := map_sub _ _ _
theorem mat_neg (A : Op n) : mat (-A) = -mat A := map_neg _ _

theorem complexMat_hom (A : Op n) :
    complexMat A = (algebraMap ℝ ℂ).mapMatrix (mat A) := rfl

theorem complexMat_sub (A B : Op n) :
    complexMat (A-B) = complexMat A - complexMat B := by
  simp only [complexMat_hom,mat_sub,map_sub]

theorem complexMat_neg (A : Op n) : complexMat (-A) = -complexMat A := by
  simp only [complexMat_hom,mat_neg,map_neg]

theorem complexMat_one : complexMat (1:Op n) = 1 := by
  rw [complexMat_hom,mat_one,map_one]

theorem complexMat_smul (t : ℝ) (A : Op n) :
    complexMat (t • A) = (t:ℂ) • complexMat A := by
  ext i j
  simp [complexMat,Matrix.map_apply]

theorem spectrum_iff (A : Op n) (z : ℂ) :
    z ∈ spectrum ℂ (complexMat A) ↔ (cp A).eval z = 0 :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

theorem cp_star (A : Op n) : cp (star A) = cp A := by
  rw [cp,cp,mat_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.charpoly_map,Matrix.charpoly_transpose,Matrix.charpoly_map]

theorem Below.adjoint (h : Below A l) : Below (star A) l := by
  unfold Below
  rwa [cp_star]

theorem spectral_shift (A : Op n) (t : ℝ) (z : ℂ) :
    (cp (A - t • 1)).eval z = 0 ↔ (cp A).eval (z+t) = 0 := by
  rw [← spectrum_iff,← spectrum_iff,complexMat_sub,complexMat_smul,complexMat_one,
    spectrum.mem_iff,spectrum.mem_iff,map_add,Algebra.algebraMap_eq_smul_one (t:ℂ),
    sub_sub_eq_add_sub]

theorem spectral_smul (A : Op n) (ht : t ≠ 0) (z : ℂ) :
    (cp (t • A)).eval z = 0 ↔ (cp A).eval (z/t) = 0 := by
  rw [← spectrum_iff,← spectrum_iff,complexMat_smul,spectrum.mem_iff,spectrum.mem_iff]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have hu := (isUnit_iff_ne_zero.mpr ht').map
    (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
  have hu' (X : Matrix (Fin n) (Fin n) ℂ) :
      IsUnit (algebraMap ℂ _ (t:ℂ) * X) ↔ IsUnit X := by rw [IsUnit.mul_iff,and_iff_right hu]
  conv_rhs => rw [← hu',mul_sub,← map_mul,mul_div_cancel₀ _ ht',
    Algebra.algebraMap_eq_smul_one (t:ℂ),smul_mul_assoc,one_mul]

theorem spectral_neg (A : Op n) (z : ℂ) :
    (cp (-A)).eval z = 0 ↔ (cp A).eval (-z) = 0 := by
  simpa [show (-1:ℝ) • A = -A by ext x i; simp,div_neg] using spectral_smul A (show (-1:ℝ) ≠ 0 by norm_num) z

theorem Below.homotopy (h : Below A 0) (ht : t ∈ Icc (0:ℝ) 1) :
    Below (t • A - (1-t) • 1) 0 := by
  intro z hz
  rw [spectral_shift] at hz
  rcases ht.1.eq_or_lt with ht'|hp
  · subst t
    rw [show (0:ℝ) • A = 0 by ext x i; simp,sub_zero,← spectrum_iff,complexMat_hom,mat_zero,map_zero,
      spectrum.mem_iff,sub_zero] at hz
    by_contra! hn
    apply hz
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr (Complex.ne_zero_of_re_pos (by simp; linarith))
  rw [spectral_smul A hp.ne'] at hz
  have hh := h _ hz
  rw [Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re,div_lt_iff₀ hp] at hh
  linarith only [hh,ht.2]

namespace Lyapunov

def system (A : Op n) : Op n →L[ℝ] Op n :=
  let L := ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)
  L (star A) + L.flip A

theorem system_apply (A H : Op n) : system A H = star A*H + H*A := rfl

def transposeL (n : ℕ) : Op n →L[ℝ] Op n :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := fun X Y => star_add X Y
      map_smul' := fun r X => by change star (r • X) = r • star X; rw [star_smul,star_trivial] }

private theorem smooth_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) (L : E →L[ℝ] E →L[ℝ] E) :
    ContDiff ℝ ∞ (fun H => L (D H) + L.flip H) :=
  (L.contDiff.comp D.contDiff).add L.flip.contDiff

theorem smooth_system : ContDiff ℝ ∞ (system (n := n)) :=
  smooth_aux (transposeL n) (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n))

theorem regular (h : Below A 0) : (system A).IsInvertible := by
  have hc : IsCoprime (mat (star A)).charpoly (mat (-A)).charpoly := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro z
    rw [← cp_eval,← cp_eval]
    by_cases hs : (cp (star A)).eval z = 0
    · right
      intro hz
      have ht := h _ ((spectral_neg A z).mp hz)
      rw [Complex.neg_re] at ht
      linarith only [ht,h.adjoint z hs]
    · exact Or.inl hs
  apply Reduction.invertible_of_trivial_kernel
  intro X hx
  rw [system_apply,← eq_neg_iff_add_eq_zero,← show X*(-A) = -(X*A) from mul_neg X A] at hx
  have he : ∀ v, star A (X v) = X ((-A) v) := fun v => DFunLike.congr_fun hx v
  exact ContinuousLinearMap.ext (intertwine_zero hc X he)

def form (A : Op n) := (system A).inverse (-1)

theorem smooth (h : Below A 0) : ContDiffAt ℝ ∞ form A := by
  have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ)) (system A) :=
    (regular h).contDiffAt_map_inverse
  exact (hi.comp A smooth_system.contDiffAt).clm_apply contDiffAt_const

theorem solve (h : Below A 0) (H : Op n) :
    form A = H ↔ star A*H + H*A = -1 := by
  rw [form,(regular h).inverse_apply_eq,eq_comm]
  rfl

theorem solved (h : Below A 0) : star A*form A + form A*A = -1 := (solve h _).mp rfl

theorem balance (h : Below A 0) (x : Vec n) :
    ⟪A x,form A x⟫ + ⟪x,form A (A x)⟫ = -‖x‖^2 := by
  have hh := congrArg (fun B : Op n => ⟪x,B x⟫) (solved h)
  simpa only [add_apply,mul_apply_eq_comp,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,neg_apply,show (1:Op n) x = x by rfl,inner_neg_right,
    real_inner_self_eq_norm_sq] using hh

end Lyapunov
end ReturnLaws
