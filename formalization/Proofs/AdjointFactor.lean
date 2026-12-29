module

public import Statement
public import Proofs.AdjointTruncate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exponential factor at the test section -/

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

def sumRate (T : DualSeries n) (j : ℕ) (a e t : ℝ) :=
  ∫ s in (0:ℝ)..t, poly T.α (j+2) (a+e*s) e

def tilt (T : DualSeries n) (j : ℕ) (a e x : ℝ) :=
  ∫ y in a..x, extra T j e y

include h

theorem extra_cont : ContinuousOn (extra T j e) (P.early l) :=
  poly_cont (p := fun i => T.α (i+1)) (fun _ => h.rates _) _ _

theorem tilt_bound (ht : x ∈ P.early l) :
    |tilt T j P.a e x| ≤ C*l := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := P.a) (b := x) (C := C) (f := extra T j e) (by
      rw [uIoc_of_le ht.1]
      intro y hy
      rw [Real.norm_eq_abs]
      exact h.scalar _ (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hy)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) h.size.le)

theorem split (hc : ContinuousOn P.lam (P.early l))
    (ht : t ∈ Icc 0 (l/e)) :
    sumRate T j P.a e t = P.S (P.a+e*t)/e + tilt T j P.a e (P.a+e*t) := by
  have he := h.small.1
  have hw := Short.scale he ht
  have ha : P.a ≤ P.a + e*t := le_add_of_nonneg_right hw.1
  have hs : Icc P.a (P.a+e*t) ⊆ P.early l := Icc_subset_Icc_right (add_le_add le_rfl hw.2)
  have hu (x) (hx : x ∈ Ioo P.a (P.a+e*t)) :
      poly T.α (j+2) x e = P.lam x + e * extra T j e x := by
    rw [rate_split,h.zero _ (hs (Ioo_subset_Icc_self hx))]
  have hh := Layer.affine (fun x => poly T.α (j+2) x e) P.a he t
  rw [smul_eq_mul,intervalIntegral.integral_congr_Ioo_of_le ha hu,
    intervalIntegral.integral_add ((hc.mono hs).intervalIntegrable_of_Icc ha)
      (((h.extra_cont.mono hs).const_mul e).intervalIntegrable_of_Icc ha),
    intervalIntegral.integral_const_mul,mul_add,inv_mul_cancel_left₀ he.ne',
    ← div_eq_inv_mul] at hh
  exact hh

theorem tilt_close (hl : 0 < l) (hc : ContinuousOn (P.transport δ) (P.early l)) :
    |tilt T j P.a e (P.a+l) - (∫ t in P.a..P.a+l, P.transport δ t)| ≤ C*l*e := by
  have ha := (lt_add_of_pos_right P.a hl).le
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := P.a) (b := P.a+l) (C := C*e) (f := fun t => extra T j e t - P.transport δ t)
    (by
      rw [uIoc_of_le ha]
      intro y hy
      rw [Real.norm_eq_abs]
      exact h.close _ (Ioc_subset_Icc_self hy))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub
    (h.extra_cont.intervalIntegrable_of_Icc ha) (hc.intervalIntegrable_of_Icc ha),
    add_sub_cancel_left,abs_of_pos hl,mul_right_comm] at hh
  exact hh

theorem exponential (hl : 0 < l) (hc : ContinuousOn (P.transport δ) (P.early l))
    (he : C*l*e ≤ 1) :
    |Real.exp (tilt T j P.a e (P.a+l)) - P.scalar δ (P.a+l) P.a| ≤
      P.scalar δ (P.a+l) P.a * (2*C*l) * e := by
  let t := tilt T j P.a e (P.a+l)
  let v := ∫ x in P.a..P.a+l, P.transport δ x
  have hh : |t-v| ≤ C*l*e := h.tilt_close hl hc
  change |Real.exp t - Real.exp v| ≤ Real.exp v * _ * _
  rw [show Real.exp t - Real.exp v = Real.exp v * (Real.exp (t-v)-1) by
    rw [mul_sub,← Real.exp_add,add_sub_cancel,mul_one],
    abs_mul,abs_of_pos (Real.exp_pos v)]
  exact (mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le (hh.trans he)).trans
    (mul_le_mul_of_nonneg_left hh two_pos.le)) (Real.exp_pos v).le).trans_eq (by ring)

theorem weight (hc : ContinuousOn P.lam (P.early l)) (ht : t ∈ Icc 0 (l/e)) :
    Real.exp (-sumRate T j P.a e t) =
      Real.exp (-tilt T j P.a e (P.a+e*t)) * Real.exp (-P.S (P.a+e*t)/e) := by
  rw [h.split hc ht,neg_add,Real.exp_add,mul_comm,neg_div]

end RowBounds
end Passage
end ReturnLaws
