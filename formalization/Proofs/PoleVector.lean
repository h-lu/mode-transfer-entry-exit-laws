module

public import Statement
public import Proofs.PoleRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport from the differentiated cyclic equations and a first correction -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

theorem rotate_step {i j : Fin k} (hj : j.val = i.val+1) : finRotate k i = j := by
  apply Fin.ext
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hn : i ≠ Fin.last k := by
      intro h; rw [h,Fin.val_last] at hj; omega
    exact (coe_finRotate_of_ne_last hn).trans hj.symm

theorem propagate {P : Fin k → Prop} (hlo : lo.val = 0) (h0 : P lo)
    (hp : ∀ i, P i → P (finRotate k i)) (j : Fin k) : P j := by
  suffices ∀ n, ∀ i : Fin k, i.val = n → P i from this j.val j rfl
  intro n
  induction n with
  | zero =>
    intro i hi
    rwa [show i = lo from Fin.ext (hi.trans hlo.symm)]
  | succ n ih =>
    intro i hi
    let j : Fin k := ⟨n,by omega⟩
    rw [← rotate_step (i := j) hi]
    exact hp j (ih j rfl)

theorem gap_deriv {l : ℝ → ℂ} (hl : HasDerivAt l w t) (i : Fin k) :
    HasDerivAt (fun x => gap d (l x) x i) (w - d i) t := by
  simpa only [gap,one_mul] using! hl.fun_sub ((hasDerivAt_id' t).mul_const (d i)).ofReal_comp

variable {c f f' V : Fin k → ℂ}

theorem vector_ne (hlo : lo.val = 0) (h0 : f lo ≠ 0) (hg : ∀ i, g i ≠ 0)
    (he : ∀ i, c i * f (finRotate k i) = g i * f i) (i) : f i ≠ 0 :=
  propagate (P := fun i => f i ≠ 0) hlo h0 (fun j hj =>
    right_ne_zero_of_mul ((he j).trans_ne (mul_ne_zero (hg j) hj))) i

theorem velocity (hg : ∀ i, g i ≠ 0) (hf : ∀ i, f i ≠ 0)
    (he : ∀ i, c i * f (finRotate k i) = g i * f i)
    (hv : ∀ i, c i * V (finRotate k i) - g i * V i = f' i + L * f i)
    (i : Fin k) :
    V (finRotate k i)/f (finRotate k i) - V i/f i = (f' i/f i + L)*(g i)⁻¹ := by
  have h := hv i
  rw [show c i = g i*f i / f (finRotate k i) from (eq_div_iff (hf _)).mpr (he i)] at h
  field_simp [hf i,hf (finRotate k i),hg i] at h ⊢
  linear_combination h

theorem solvability (hg : ∀ i, g i ≠ 0) (hf : ∀ i, f i ≠ 0) (hr : res g ≠ 0)
    (he : ∀ i, c i * f (finRotate k i) = g i * f i)
    (hv : ∀ i, c i * V (finRotate k i) - g i * V i = f' i + L * f i) :
    (∑ i, mass g i * (f' i / f i)) = -L := by
  have hh := cycle_sum (fun i => V i / f i)
  simp only [velocity hg hf he hv,add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [mass,div_mul_eq_mul_div,← Finset.sum_div]
  apply (div_eq_iff hr).mpr
  rw [neg_mul]
  calc
    _ = ∑ i, f' i / f i * (g i)⁻¹ := Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := eq_neg_of_add_eq_zero_left hh

end Pole
end ReturnLaws
