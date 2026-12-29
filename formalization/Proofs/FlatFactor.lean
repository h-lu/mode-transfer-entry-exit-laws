module

public import Statement
public import Proofs.FlatOrder
public import Proofs.ReturnRatio
public import Proofs.PassageRegular

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## When one tested factor vanishes to all polynomial orders -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {j : ℕ} {k : Fin m}

theorem poly_factor (hp : P.EntrySide γ) (hv : Poly (P.V X δ) P.a P.v) (k : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℝ, Small fun e => |P.factor X δ e k| ≤ C*e^p := by
  obtain ⟨A,_,B,hB,he⟩ := hv
  refine ⟨‖P.l (P.right k)‖*B,by positivity,-A,?_⟩
  filter_upwards [he] with e hh
  have hh' := hh (P.left k) (hp.left k).1 (P.right k)
    ⟨(hp.cuts k).2.1.le,(hp.right k).1.2⟩
  have h₁ := (P.V X δ e (P.right k) (P.left k)).le_of_opNorm_le hh' (P.r (P.left k))
  rw [(hp.spectral (hp.left k)).2.2,mul_one] at h₁
  rw [factor,← Real.norm_eq_abs,mul_assoc]
  exact ((P.l (P.right k)).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))

theorem factor_flat (hp : P.EntrySide γ) (hv : Poly (P.V X δ) P.a P.v)
    (hk : Flat fun e => P.factor X δ e k) :
    Flat fun e => ∏ j, P.factor X δ e j := by
  have hh (S : Finset (Fin m)) :
      Flat fun e => (∏ j ∈ S, P.factor X δ e j) * P.factor X δ e k := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,one_mul] using hk
    | @insert j S hj ih =>
      obtain ⟨C,hc,p,hb⟩ := poly_factor hp hv j
      simp_rw [Finset.prod_insert hj,mul_assoc]
      exact ih.mul_of_bound (u := fun e => P.factor X δ e j) hc hb
  have h := hh (Finset.univ.erase k)
  simpa only [Finset.prod_erase_mul _ _ (Finset.mem_univ k)] using h

theorem product_flat (hp : P.EntrySide γ) (hv : Poly (P.V X δ) P.a P.v)
    (hk : Flat fun e => P.factor X δ e k) (j : ℕ) :
    Flat fun e => P.K X δ e (P.incidentAt X δ j e) P.u := by
  have hh := factor_flat hp hv hk
  let b := P.E X δ j * Real.exp (∫ t in P.regularSet ∩ Icc P.a P.u, P.transport δ t)
  have hb : Small fun e => |e^j*b| ≤ |b| * e^(j:ℝ) := by
    filter_upwards [ScaleLimit.pos] with e he
    rw [Real.rpow_natCast,abs_mul,abs_of_pos (by positivity : 0 < e^j),mul_comm]
  have he := hh.mul_of_bound (u := fun e => e^j*b) (abs_nonneg _) hb
  simp only [b,mul_assoc] at he
  simp only [K,product_u,prefactor,incidentAt,mul_assoc]
  exact he

theorem flat_match {E : ℝ → ℝ} (hc : 0 < C) (hξ : 0 < ξ)
    (h : Small fun e => P.Match X δ e χ (E e) C ξ)
    (hk : Flat fun e => P.K X δ e (E e) P.u) : Flat fun e => P.amp δ e χ := by
  apply hk.transfer (C := C+1) (p := 0) (L := C) (by positivity) hξ
  filter_upwards [h,Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with e hm he
  let y := P.K X δ e (E e) P.u
  have hv : |P.amp δ e χ-y| ≤ C*(e*|y|+Real.exp (-ξ/e)) := hm.2
  rw [Real.rpow_zero,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  have hu := abs_sub_le (P.amp δ e χ) y 0
  rw [sub_zero,sub_zero] at hu
  have hs := mul_le_of_le_one_left (abs_nonneg y) he.2.le
  change _ ≤ (C+1)*|y|+_
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hs hc.le]

theorem order_of_ne (hn : ¬∀ j, P.E X δ j = 0) : ∃ j, ∃ β > 0, P.Order X δ j β := by
  classical
  have hh := not_forall.mp hn
  exact ⟨Nat.find hh,_,abs_pos.mpr (Nat.find_spec hh),
    fun _ hi => of_not_not (Nat.find_min hh hi),le_rfl⟩

end Passage
end ReturnLaws
