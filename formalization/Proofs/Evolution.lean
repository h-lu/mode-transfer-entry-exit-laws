module

public import Statement
public import Proofs.Scalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Composition, reverse evolution, and subtraction of a rate -/
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {A : ℝ → Op n} {e a b x y z : ℝ} {g : ℝ → ℝ}

theorem Evolves.self (h : Evolves A e a b) (hx : x ∈ Icc a b) :
    evol A e x x = 1 := (h x hx).1

theorem Evolves.chain (h : Evolves A e a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    evol A e x y * evol A e y z = evol A e x z := ((h z hz).2 x hx).2.2 y hy

theorem Evolves.forward (h : Evolves A e a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => evol A e t y)
      ((1/e) • (A x * evol A e x y)) (Icc a b) x := ((h y hy).2 x hx).2.1

theorem Evolves.cont (h : Evolves A e a b) (hy : y ∈ Icc a b) :
    ContinuousOn (fun t => evol A e t y) (Icc a b) :=
  fun _ hx => (h.forward hx hy).continuousWithinAt

theorem Evolves.initial_vector (h : Evolves A e a b) (hx : x ∈ Icc a b)
    (v : Vec n) : evol A e x x v = v := by rw [h.self hx]; rfl

theorem equation_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (df : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y :=
  Volterra.unique (B := fun _ => 0) (W := fun _ => f y) continuousOn_const hy rfl
    df (fun _ _ => hasDerivWithinAt_const _ _ _) hx

theorem op_star_smul (r : ℝ) (X : Op n) : star (r • X) = r • star X := by
  rw [star_smul,star_trivial]

local instance : ContinuousStar (Op n) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec n) (F := Vec n)).continuous⟩

theorem op_neg_mul (X Y : Op n) : (-X) * Y = -(X * Y) := neg_mul X Y

theorem op_mul_neg (X Y : Op n) : X * (-Y) = -(X * Y) := mul_neg X Y

theorem op_star_neg (X : Op n) : star (-X) = -star X := star_neg X

theorem op_star_star (X : Op n) : star (star X) = X := star_star X

theorem dual_deriv (hA : ContinuousOn A (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => star (evol (fun u => -star (A u)) e t y))
      (-((1/e) • (star (evol (fun u => -star (A u)) e x y) * A x))) (Icc a b) x := by
  have he := evolves_of_continuous (A := fun t => -star (A t)) hA.star.neg e
  have eq (r : ℝ) (X : Op n) : r • (-X) = -(r • X) := smul_neg r X
  simpa only [op_star_smul,star_mul,op_star_neg,op_star_star,op_mul_neg,eq] using
    (he.forward hx hy).star

theorem dual_evol (hA : ContinuousOn A (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    star (evol (fun u => -star (A u)) e x y) = evol A e y x := by
  let W := fun t => star (evol (fun u => -star (A u)) e t y)
  have he := evolves_of_continuous hA e
  have he' := evolves_of_continuous (A := fun t => -star (A t)) hA.star.neg e
  have d : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => W t * evol A e t y) 0 (Icc a b) t := by
    intro t ht
    simpa only [W,op_neg_mul,op_smul_mul,op_mul_smul,mul_assoc,neg_add_cancel]
      using (dual_deriv hA e ht hy).fun_mul (he.forward ht hy)
  have h := equation_const d hx hy
  change W x * evol A e x y = W y * evol A e y y at h
  have hy' : W y = 1 := by unfold W; rw [he'.self hy, star_one]
  rw [hy',he.self hy,one_mul] at h
  have H := congrArg (fun T => T * evol A e y x) h
  simpa only [mul_assoc,he.chain hx hy hx,he.self hx,mul_one,one_mul] using H

theorem evol_reverse (hA : ContinuousOn A (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => evol A e y t)
      (-((1/e) • (evol A e y x * A x))) (Icc a b) x := by
  rw [← dual_evol hA e hx hy]
  exact (dual_deriv hA e hx hy).congr (fun t ht => (dual_evol hA e ht hy).symm)
    (dual_evol hA e hx hy).symm

theorem evol_reverse_cont (hA : ContinuousOn A (Icc a b)) (e : ℝ)
    (hy : y ∈ Icc a b) : ContinuousOn (fun t => evol A e y t) (Icc a b) :=
  fun _ hx => (evol_reverse hA e hx hy).continuousWithinAt


/-- Exponential of the oriented integrated loss. The derivative and the
composition identities below use the same orientation as `normEvol`. -/
def discount (g : ℝ → ℝ) (e t s : ℝ) :=
  Real.exp (-(∫ u in s..t, g u)/e)

@[simp] theorem discount_self (g : ℝ → ℝ) (e x : ℝ) : discount g e x x = 1 := by
  simp [discount]

theorem discount_pos (g : ℝ → ℝ) (e x y : ℝ) : 0 < discount g e x y := Real.exp_pos _

theorem discount_le_one (he : 0 < e) (hxy : y ≤ x) (hg : ∀ t ∈ Icc y x, 0 ≤ g t) :
    discount g e x y ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (intervalIntegral.integral_nonneg hxy hg)) he.le

theorem discount_chain (hg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    discount g e x y * discount g e y z = discount g e x z := by
  unfold discount
  rw [← Real.exp_add, ← add_div, ← neg_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals
      (hg.mono (uIcc_subset_Icc hz hy)).intervalIntegrable
      (hg.mono (uIcc_subset_Icc hy hx)).intervalIntegrable]

theorem discount_forward (hg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => discount g e t y)
      (discount g e x y * (-g x/e)) (Icc a b) x :=
  ((Volterra.primitive hg hy hx).neg.div_const e).exp

theorem discount_reverse (hg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => discount g e y t)
      (discount g e y x * (g x/e)) (Icc a b) x := by
  simp only [discount, ← intervalIntegral.integral_symm]
  exact ((Volterra.primitive hg hy hx).div_const e).exp

theorem discount_cont (hg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hy : y ∈ Icc a b) : ContinuousOn (fun t => discount g e t y) (Icc a b) :=
  fun _ hx => (discount_forward hg e hx hy).continuousWithinAt

theorem discount_rev_cont (hg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hy : y ∈ Icc a b) : ContinuousOn (discount g e y) (Icc a b) :=
  fun _ hx => (discount_reverse hg e hx hy).continuousWithinAt

theorem normEvol_chain (hA : Evolves A e a b) (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    normEvol A g e x y * normEvol A g e y z = normEvol A g e x z := by
  change (discount g e x y • evol A e x y) * (discount g e y z • evol A e y z) =
    discount g e x z • evol A e x z
  rw [op_smul_mul,op_mul_smul,smul_smul,discount_chain hg e hx hy hz,hA.chain hx hy hz]

theorem scaled_derivative {U : ℝ → Op n} {H : Op n}
    (hU : HasDerivWithinAt U ((1/e) • H) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => discount g e t y • U t)
      ((1/e) • (discount g e x y • (H - g x • U x))) (Icc a b) x := by
  have hs (r : ℝ) (X Y : Op n) : r • (X-Y) = r • X - r • Y := smul_sub _ _ _
  have heq : discount g e x y * (-g x/e) = -(1/e * discount g e x y * g x) := by ring
  have hn (r : ℝ) (X : Op n) : (-r) • X = -(r • X) := neg_smul r X
  have h := (discount_forward hg e hx hy).smul hU
  rw [hs,hs]
  simpa only [Pi.smul_apply,smul_smul,heq,hn,sub_eq_add_neg,
    mul_comm (discount g e x y) (1/e),mul_assoc] using! h

theorem normEvol_forward (hA : Evolves A e a b) (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => normEvol A g e t y)
      ((1/e) • ((A x - g x • 1) * normEvol A g e x y)) (Icc a b) x := by
  change HasDerivWithinAt _ ((1/e) • ((A x - g x • 1) * (discount g e x y • evol A e x y))) _ _
  rw [op_mul_smul,sub_mul,op_smul_mul,one_mul]
  exact scaled_derivative (hA.forward hx hy) hg hx hy

end ReturnLaws

