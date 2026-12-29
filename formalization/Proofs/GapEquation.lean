module

public import Statement
public import Proofs.GapExpansion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Factoring out the first transport correction in the differential equation -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Arc
variable {J : P.Arc a b} {N : ℝ} {v : Vec n} {f : ℝ → Vec n}


open Expansion
variable (J) in
def column (X : ℝ → ℝ) (δ e : ℝ) (v : Vec n) (t : ℝ) :=
  discount (J.c δ) 1 t a • normEvol (P.A X δ e) P.lam e t a v

variable (J) in
def delta (X : ℝ → ℝ) (δ e t : ℝ) : Op n :=
  normalized P X δ e t - J.c δ t • (1 : Op n)

variable (J) in
def coeffRow (X : ℝ → ℝ) (δ e t : ℝ) :=
  deriv J.L t + (J.L t).comp (J.delta X δ e t)

def Runs (J : P.Arc a b) (X : ℝ → ℝ) (δ e : ℝ) (f : ℝ → Vec n) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt f
    ((1/e) • J.B t (J.Q t (f t)) + J.delta X δ e t (f t)) (Icc a b) t

theorem kernel (J : P.Arc a b) (ht : t ∈ Icc a b) (y : Vec n) : J.L t (J.Q t y) = 0 := by
  simp [Q,(J.unit ht).1.2.2]

theorem principal (J : P.Arc a b) (ht : t ∈ Icc a b) (y : Vec n) :
    J.B t (J.Q t y) = P.A₀ t y - P.lam t • y := by
  rw [J.block ht]
  simp only [damp,outer,sub_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    J.kernel ht y,zero_smul,sub_zero,one_apply_eq_self]
  simp only [Q,map_sub,map_smul,(J.unit ht).1.1]
  module

theorem annihilate (J : P.Arc a b) (ht : t ∈ Icc a b) (y : Vec n) :
    J.L t (J.B t (J.Q t y)) = 0 := by
  rw [J.principal ht y,map_sub,map_smul]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (J.unit ht).1.2.1 y)

theorem start (J : P.Arc a b) (h : P.Expansion X δ e M) (v : Vec n) :
    J.column X δ e v a = v := by
  simp [column,normEvol,h.flow.self (J.domain (left_mem_Icc.mpr J.span.le))]

theorem runs (J : P.Arc a b) (h : P.Expansion X δ e M) (v : Vec n) :
    J.Runs X δ e (J.column X δ e v) := by
  intro t ht
  have ha := left_mem_Icc.mpr J.span.le
  have hd := discount_forward (J.transport_cont h.corr) 1 ht ha
  have hh := (normEvol_forward h.flow h.rate (J.domain ht) (J.domain ha)).mono J.domain
  rw [J.principal ht]
  apply (hd.fun_smul (hh.clm_apply (hasDerivWithinAt_const t (Icc a b) v))).congr_deriv
  have hm (A B : Op n) (z) : (A * B) z = A (B z) := rfl
  simp only [column,delta,normalized,smul_apply,sub_apply,hm,one_apply_eq_self,
    map_smul,map_zero,add_zero,div_one]
  module

theorem Runs.amplitude (h : J.Runs X δ e f) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x => J.L x (f x)) (J.coeffRow X δ e t (f t)) (Icc a b) t := by
  have hd := (J.ll ht).hasDerivWithinAt.clm_apply (h _ ht)
  rw [map_add,map_smul,J.annihilate ht,smul_zero,zero_add] at hd
  exact hd

theorem Runs.complement (h : J.Runs X δ e f) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x => J.Q x (f x)) ((1/e) • J.B t (J.Q t (f t)) +
      (J.delta X δ e t (f t) - J.L t (f t) • deriv J.V t - J.coeffRow X δ e t (f t) • J.V t))
      (Icc a b) t := by
  apply ((h t ht).fun_sub ((h.amplitude ht).fun_smul (J.vv ht).hasDerivWithinAt)).congr_deriv
  abel

theorem balance (J : P.Arc a b) (ht : t ∈ Icc a b) (X : ℝ → ℝ) (δ e : ℝ) :
    J.coeffRow X δ e t (J.V t) =
    J.L t ((normalized P X δ e t - P.A₁ δ t) (J.V t)) := by
  simp only [coeffRow,delta,c,add_apply,ContinuousLinearMap.comp_apply,sub_apply,smul_apply,
    one_apply_eq_self,map_sub,map_smul,(J.unit ht).1.2.2,smul_eq_mul,mul_one]
  linarith only [J.tangent ht]

end Arc
end Passage
end ReturnLaws
