module

public import Statement
public import Proofs.AdjointFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact differential identity for the weighted nonlinear entrance test -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Adjoint
variable {T : DualSeries n} {j k : ℕ} {B : ℝ → ℝ → Op n}
namespace RowBounds
variable (h : P.RowBounds X δ l T j e C)

def test (P : Passage n d m) (X : ℝ → ℝ) (δ : ℝ) (T : DualSeries n) (j : ℕ) (e t : ℝ) :=
  Real.exp (-sumRate T j P.a e t) *
    poly T.row (j+2) (P.a+e*t) e ((P.layer X δ e).2 t)

def source (P : Passage n d m) (X : ℝ → ℝ) (δ : ℝ) (T : DualSeries n) (j : ℕ) (e t : ℝ) :=
  Real.exp (-sumRate T j P.a e t) *
    Adjoint.residual (fun x e => P.A X δ e x) T (j+2) (P.a+e*t) e ((P.layer X δ e).2 t)

theorem start (hy : P.EntryIVP X δ e (P.layer X δ e)) :
    test P X δ T j e 0 = ValidIntegral.initial P δ T (j+2) e := by
  rw [test,hy.2.1,sumRate,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul,
    mul_zero,add_zero]
  rfl

include h

theorem mem (ht : t ∈ Icc 0 (l/e)) : P.a+e*t ∈ P.early l := by
  have hv := Short.scale h.small.1 ht
  exact ⟨le_add_of_nonneg_right hv.1,add_le_add le_rfl hv.2⟩

theorem integral_deriv (hl : 0 < l) (ht : t ∈ Icc 0 (l/e)) :
    HasDerivWithinAt (sumRate T j P.a e) (poly T.α (j+2) (P.a+e*t) e) (Icc 0 (l/e)) t := by
  have hc := (poly_cont h.rates (j+2) e).comp
    (f := fun t => P.a+e*t) (s := Icc 0 (l/e)) (by fun_prop) (fun _ hs => h.mem hs)
  exact Volterra.primitive hc (left_mem_Icc.mpr (div_pos hl h.small.1).le) ht

theorem row_deriv (ht : t ∈ Icc 0 (l/e)) :
    HasDerivAt (fun s => poly T.row (j+2) (P.a+e*s) e)
      (e • change T.row (j+2) (P.a+e*t) e) t := by
  have hd := (poly_diff h.rows (h.mem ht) (j+2) e).scomp t
    (((hasDerivAt_id' t).const_mul e).const_add P.a)
  rwa [mul_one] at hd

theorem integrand_eq (hl : P.Short X l) (ht : t ∈ Icc 0 (l/e)) :
    P.integrand X δ T (j+2) e t = Real.exp (-sumRate T j P.a e t) *
      poly T.row (j+2) (P.a+e*t) e (P.remainder X δ e t) := by
  have he : (∫ s in (0:ℝ)..t, poly T.α (j+2) (P.a+X (e*s)) e) = sumRate T j P.a e t := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    dsimp only
    rw [hl.at_time h.small.1 (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))]
  unfold integrand
  unfold poly at he ⊢
  simp only [he,hl.at_time h.small.1 ht]

theorem test_deriv (hl : P.Short X l) (hy : P.EntryIVP X δ e (P.layer X δ e))
    (ht : t ∈ Icc 0 (l/e)) :
    HasDerivWithinAt (test P X δ T j e)
      (P.integrand X δ T (j+2) e t + source P X δ T j e t) (Icc 0 (l/e)) t := by
  have hd := (hy.2.2 t ht.1).2
  have hv := ((h.row_deriv ht).clm_apply hd).hasDerivWithinAt (s := Icc 0 (l/e))
  apply (((h.integral_deriv hl.pos ht).neg.exp).mul hv).congr_deriv
  rw [h.integrand_eq hl ht]
  simp only [source,Adjoint.residual,remainder,hl.at_time h.small.1 ht,sub_apply,
    add_apply,Pi.neg_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,map_sub]
  ring

theorem source_bound (hc : ContinuousOn P.lam (P.early l))
    (ht : t ∈ Icc 0 (l/e))
    (hw : ‖Real.exp (-P.S (P.a+e*t)/e) • (P.layer X δ e).2 t‖ ≤ M) :
    |source P X δ T j e t| ≤ Real.exp (C*l) * (C*e^(j+3) * M) := by
  have he := h.small.1
  have hp := h.size
  have hz := h.mem ht
  have hi := Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp (h.tilt_bound hz)).1)
  have hh := ContinuousLinearMap.le_of_opNorm_le _ (h.error _ hz)
    (Real.exp (-P.S (P.a+e*t)/e) • (P.layer X δ e).2 t)
  rw [source,h.weight hc ht,mul_assoc,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul hi _ (abs_nonneg _) (Real.exp_pos _).le
  rw [map_smul,smul_eq_mul,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hw (by positivity))


end RowBounds
end Passage
end ReturnLaws
