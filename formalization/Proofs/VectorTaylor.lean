module

public import Statement
public import Proofs.ShotStop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Remainder and radial derivative for a vector field of a given order -/

set_option synthInstance.maxHeartbeats 160000
namespace VectorTaylor
variable {E F Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {f : E → F} {p j : ℕ} {r K : ℝ} {x y : E}

def piece (p : ℕ) (f : E → F) (x : E) :=
  (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p f 0 (fun _ => x)

structure Data (p : ℕ) (f : E → F) (r K : ℝ) : Prop where
  pos : 0 < r
  large : 1 ≤ K
  smooth : ∀ y, ‖y‖ ≤ r → ContDiffAt ℝ ∞ f y
  vanish : ∀ i < p, iteratedFDeriv ℝ i f 0 = 0
  bound : ∀ i ≤ p+1, ∀ y, ‖y‖ ≤ r → ‖iteratedFDeriv ℝ i f y‖ ≤ K

theorem piece_scale (p : ℕ) (f : E → F) (a : ℝ) (x : E) :
    piece p f (a • x) = a^p • piece p f x := by
  unfold piece
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => a) (fun _ => x)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact smul_comm _ _ _

theorem piece_deriv (p : ℕ) (f : E → F) (x : E) :
    piece p (fderiv ℝ f) x x = ((p:ℝ)+1) • piece (p+1) f x := by
  rw [piece,piece,smul_apply,iteratedFDeriv_succ_apply_right,
    smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show ((p:ℝ)+1)*(((p:ℝ)+1)*p.factorial)⁻¹ = (p.factorial:ℝ)⁻¹ by field_simp]
  rfl

namespace Data
variable (h : Data p f r K)
include h

theorem diff (hx : ‖x‖ ≤ r) : DifferentiableAt ℝ f x :=
  (h.smooth _ hx).differentiableAt (by simp)

theorem positive : 0 < K := zero_lt_one.trans_le h.large

omit h in
theorem slope (h : Data (p+1) f r K) : Data p (fderiv ℝ f) r K := by
  refine ⟨h.pos,h.large,fun _ hx => (h.smooth _ hx).fderiv_right (by simp),?_,?_⟩
  · intro i hi
    rw [← norm_eq_zero,norm_iteratedFDeriv_fderiv,h.vanish _ (by omega),norm_zero]
  intro i hi x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ (by omega) _ hx

variable [CompleteSpace F]

theorem remainder (hj : j ≤ p) (hx : ‖x‖ ≤ r) :
    ‖f x - ∑ i ∈ Finset.range (j+1), piece i f x‖ ≤ K*‖x‖^(j+1) := by
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖(0:E) + t • x‖ ≤ r := by
    rw [zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
  have he := map_add_eq_sum_add_integral_iteratedFDeriv (x := (0:E)) (y := x) (n := j)
    (fun t ht => (h.smooth _ (hs t ht)).of_le (by simp))
  rw [zero_add] at he
  unfold piece
  rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos j)))).trans ?_
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*‖x‖^(j+1)) ?_)
  · simp
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le))).trans ?_
  have H := (iteratedFDeriv ℝ (j+1) f (0 + t • x)).le_opNorm (fun _ => x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  exact H.trans (mul_le_mul_of_nonneg_right (h.bound _ (by omega) _
    (hs _ (Ioc_subset_Icc_self ht))) (by positivity))


omit [CompleteSpace F] in
theorem low (x : E) : ∑ i ∈ Finset.range p, piece i f x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [piece,h.vanish i (Finset.mem_range.mp hi)]

theorem error (hx : ‖x‖ ≤ r) : ‖f x - piece p f x‖ ≤ K*‖x‖^(p+1) := by
  have he := h.remainder le_rfl hx
  rw [Finset.sum_range_succ,h.low,zero_add] at he
  exact he

theorem value (hp : 0 < p) (hx : ‖x‖ ≤ r) : ‖f x‖ ≤ K*‖x‖^p := by
  have he := h.remainder (Nat.sub_le p 1) hx
  rw [Nat.sub_add_cancel hp,h.low,sub_zero] at he
  exact he

omit h in
theorem radial (h : Data (p+1) f r K) (hx : ‖x‖ ≤ r) :
    ‖fderiv ℝ f x x - ((p:ℝ)+1) • piece (p+1) f x‖ ≤ K*‖x‖^(p+2) := by
  rw [← piece_deriv,← sub_apply,pow_succ,← mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h.slope.error hx) (norm_nonneg _))

omit h in
theorem lip (h : Data (p+1) f r K) (hp : 0 < p) {a : ℝ} (ha : a ≤ r)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) : ‖f x - f y‖ ≤ K*a^p*‖x-y‖ := by
  have h' {z} (hz : z ∈ Metric.closedBall (0:E) a) : ‖z‖ ≤ a := by simpa using hz
  apply (convex_closedBall (0:E) a).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => h.diff ((h' hz).trans ha)) _ (by simpa using hy) (by simpa using hx)
  intro z hz
  exact (h.slope.value hp ((h' hz).trans ha)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h' hz) _) h.positive.le)

end Data

theorem partial_cd {g : Λ → E → F} {q : Λ} (h : ContDiffAt ℝ ∞ (Function.uncurry g) (q,x))
    (j : ℕ) : ContDiffAt ℝ ∞
      (fun z : Λ × E => iteratedFDeriv ℝ j (g z.1) z.2) (q,x) := by
  induction j with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp _ h
  | succ j ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    have hh : ContDiffAt ℝ ∞
        (Function.uncurry (fun z : Λ × E => iteratedFDeriv ℝ j (g z.1))) ((q,x),x) :=
      ContDiffAt.comp (g := fun z : Λ × E => iteratedFDeriv ℝ j (g z.1) z.2)
        (f := fun u : (Λ × E) × E => (u.1.1,u.2)) ((q,x),x) ih (by fun_prop)
    have ha := ContDiffAt.fderiv (f := fun z : Λ × E => iteratedFDeriv ℝ j (g z.1))
      (g := Prod.snd) (x₀ := (q,x)) (m := ∞) (n := ∞) hh contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F).symm.contDiff.contDiffAt.comp
      (q,x) ha

end VectorTaylor
end ReturnLaws

