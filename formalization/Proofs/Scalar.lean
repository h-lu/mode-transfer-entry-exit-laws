module

public import Statement
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Basic Euclidean operators and scalar evolution -/

variable {n : ℕ}

@[simp] theorem coord_axis (i j : Fin n) :
    coordinate i (axis j) = if i = j then 1 else 0 :=
  PiLp.single_apply 2 ℝ j 1 i

@[simp] theorem norm_axis (i : Fin n) : ‖axis i‖ = 1 := by
  unfold axis
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]

theorem coord_le (v : Vec n) (i : Fin n) : |coordinate i v| ≤ ‖v‖ :=
  PiLp.norm_apply_le v i

@[simp] theorem mat_op (f : Fin n → Fin n → ℝ) : mat (op f) = Matrix.of f := by
  unfold mat op
  rw [StarAlgEquiv.symm_apply_apply]

@[simp] theorem mat_zero : mat (0 : Op n) = 0 := map_zero _
@[simp] theorem mat_one : mat (1 : Op n) = 1 := map_one _
@[simp] theorem mat_mul (X Y : Op n) : mat (X*Y) = mat X * mat Y := map_mul _ _ _
@[simp] theorem mat_add (X Y : Op n) : mat (X+Y) = mat X + mat Y := map_add _ _ _
@[simp] theorem mat_smul (r : ℝ) (X : Op n) : mat (r • X) = r • mat X := map_smul _ _ _
theorem mat_injective : Function.Injective (mat (n := n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.injective

theorem cp_scalar (r : ℝ) :
    cp (r • (1 : Op n)) = (Polynomial.X - Polynomial.C (r : ℂ)) ^ n := by
  have eq : (mat (r • (1 : Op n))).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun _ => (r:ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [cp,eq,Matrix.charpoly_diagonal]
  simp

theorem cp_scalar_one (r : ℝ) :
    cp (r • (1 : Op 1)) = Polynomial.X - Polynomial.C (r : ℂ) := by
  rw [cp_scalar,pow_one]

theorem scalar_absc (r : ℝ) : absc (r • (1 : Op 1)) = r := by
  have E : {s : ℝ | ∃ z : ℂ, (cp (r • (1 : Op 1))).eval z = 0 ∧ z.re = s} = {r} := by
    ext s
    simp [cp_scalar_one,sub_eq_zero,eq_comm]
  rw [absc,E,csSup_singleton]

theorem scalar_leader (r g : ℝ) : Leader (r • (1 : Op 1)) r g := by
  unfold Leader
  rw [cp_scalar_one]
  refine ⟨Polynomial.rootMultiplicity_X_sub_C_self, fun z hz h => ?_⟩
  exact (h (by simpa [sub_eq_zero] using hz)).elim

theorem scalar_unit (r : ℝ) :
    UnitLine (r • (1 : Op 1)) r (axis 0) (coordinate 0) := by
  refine ⟨⟨by simp,?_,by simp⟩, norm_axis _⟩
  ext v
  simp

theorem evol_vector {A : ℝ → Op n} {a b e s : ℝ}
    (hA : ContinuousOn A (Icc a b)) (hs : s ∈ Icc a b) (v : Vec n) :
    (fun t => evol A e t s v) s = v ∧ ∀ x ∈ Icc a b,
    HasDerivWithinAt (fun t => evol A e t s v)
      ((1/e) • A x (evol A e x s v)) (Icc a b) x := by
  obtain ⟨h0,h⟩ := evolves_of_continuous hA e s hs
  refine ⟨by simp [h0], fun x hx => ?_⟩
  simpa only [smul_apply,mul_apply_eq_comp,map_zero,add_zero] using
    (h x hx).2.1.clm_apply (hasDerivWithinAt_const x (Icc a b) v)

/-- Scalar generators in any finite dimension can be integrated without a
positivity hypothesis on the primitive or its derivative. -/
theorem evol_of_primitive {a b x s e : ℝ} {l S : ℝ → ℝ}
    (hl : ContinuousOn l (Icc a b)) (hS : ∀ t ∈ Icc a b, HasDerivWithinAt S (l t) (Icc a b) t)
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) (n : ℕ) :
    evol (fun t => l t • (1 : Op n)) e x s = Real.exp ((S x - S s)/e) • (1 : Op n) := by
  let A := fun t => l t • (1 : Op n)
  have hA : ContinuousOn A (Icc a b) := hl.smul continuousOn_const
  have he := evolves_of_continuous hA e s hs
  refine matrix_unique (Y := fun t => evol A e t s)
    (W := fun t => Real.exp ((S t-S s)/e) • (1 : Op n))
    hA hs (by simp [he.1]) (fun t ht => (he.2 _ ht).2.1) ?_ hx
  intro t ht
  have h := (((hS t ht).sub_const (S s)).div_const e).exp.smul_const (1 : Op n)
  simp only [A, op_smul_mul,one_mul,smul_smul]
  convert h using 2
  ring

end ReturnLaws

