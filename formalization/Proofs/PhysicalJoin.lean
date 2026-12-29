module

public import Statement
public import Proofs.PhysicalCut
public import Proofs.ReturnRoot
public import Proofs.LeadingRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Change of normalization in the complete physical hit law -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

def retune (P : Passage n d 1) (f : ℝ → ℝ) (e B : ℝ) :=
  B * Real.exp ((P.cutShift f - P.cutShift (P.rate e))/e)

variable {B rx rt : ℝ} {extra : ℝ → Prop}

theorem retune_ne (h : B ≠ 0) : P.retune f e B ≠ 0 :=
  mul_ne_zero h (Real.exp_pos _).ne'

theorem retune_cost (he : 0 < e) (h : B ≠ 0) :
    costReal e (P.retune f e B) =
      costReal e B + P.cutShift (P.rate e) - P.cutShift f := by
  rw [retune,costReal,costReal,abs_mul,abs_of_pos (Real.exp_pos _),
    Real.log_mul (abs_ne_zero.mpr h) (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

theorem retune_join (hp : P.EntrySide γ) (hv : P.Rate e η) (he : 0 < e) (h : B ≠ 0)
    (hf : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut)) :
    (P.withCut f).Join e (fun x => B * P.carry δ x) t ↔
      P.Join e (fun x => P.retune f e B * P.carry δ x) t := by
  change (P.withCut f).Join e (fun x => B * (P.withCut f).carry δ x) t ↔ _
  rw [join_iff_mark h,join_iff_mark (retune_ne h),retune_cost he h]
  unfold Mark pivot
  change (t ∈ Icc P.u P.v ∧ (P.withCut f).action e t +
    e * (∫ s in P.u..t, P.transport δ s) = _) ↔ _
  apply and_congr_right
  intro ht
  rw [withCut_action hp hv ht hf,hv.one_cut hp ht]
  constructor <;> intro hh <;> linarith

theorem retune_hit (hp : P.EntrySide γ) (hv : P.Rate e η) (he : 0 < e) (h : B ≠ 0)
    (hf : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut))
    (hh : P.HitLaw δ e (fun t => P.retune f e B * P.carry δ t) rx rt C extra) :
    (P.withCut f).HitLaw δ e (fun t => B * P.carry δ t) rx rt C extra := by
  obtain ⟨p,hp',hu,ha,x,hx,Y,hy,ho,hacc⟩ := hh
  refine ⟨p,(retune_join hp hv he h hf).mpr hp',
    fun t ht => hu t ((retune_join hp hv he h hf).mp ht),ha,x,hx,Y,hy,ho,?_⟩
  change P.Accuracy δ e p (sgn (B * P.carry δ p)) rx rt C x Y
  dsimp only at hacc
  rw [sgn_pos_factor (P.carry_strict δ p),retune,sgn_pos_factor (Real.exp_pos _)] at hacc
  rwa [sgn_pos_factor (P.carry_strict δ p)]

end Passage
end ReturnLaws
