module

public import Statement
public import Proofs.MassAccumulation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The estimate through the entire even tail, and the physical endpoint -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def totalError (S : Shot s) (C K L B : ℝ) := S.tolerance C K L B + S.front C K
def hitResidual (S : Shot s) (K L B : ℝ) :=
  (S.innerCost K L B + S.outerCost K)/(S.δ/2)^S.D.p
def accuracy (S : Shot s) (C K L B : ℝ) := S.totalError C K L B + S.hitResidual K L B

namespace Band
variable (h : S.Band T e d C ξ K L B)
include h

theorem total_pos : 0 < S.totalError C K L B := add_pos h.tol_pos h.front_pos
theorem hitResidual_pos : 0 < S.hitResidual K L B :=
  div_pos (add_pos h.inner_pos h.outer_pos) (pow_pos (half_pos h.stage.pos) _)
theorem accuracy_pos : 0 < S.accuracy C K L B := add_pos h.total_pos h.hitResidual_pos

theorem rest (hn : Even S.D.n) (t : ℝ) :
    S.mass e d t - S.mass e d (B*S.length e d) ≤ S.edge*e := by
  have hm : S.mass e d t < S.G e d*S.Jinf :=
    mul_lt_mul_of_pos_left (h.stage.J_lt hn _) h.sample.parameter
  exact (sub_le_sub hm.le le_rfl).trans
    (h.scale.mass_rest h.sample.height h.feedback h.cut hn)

theorem drift (hn : Even S.D.n) (hu : S.StopAt e d u) (ht : t ≤ u)
    (hw : B*S.length e d ≤ t) :
    let x := B*S.length e d
    |S.stock e d t + S.mass e d t - (S.stock e d x + S.mass e d x)| ≤ S.front C K*e := by
  have hx : B*S.length e d ∈ Icc (-S.T₁) u :=
    ⟨(neg_nonpos.mpr h.stage.length.le).trans h.width.le,hw.trans ht⟩
  have hy : t ∈ Icc (-S.T₁) u := ⟨hx.1.trans hw,ht⟩
  have hs := h.stock_anti hu hx hy hw
  have hd := h.decrease hu hx hy hw
  have hm := h.sample.mono.monotone hw
  have hh := h.rest hn t
  have he := h.sample.eps
  have ha := h.stage.edge_pos h.feedback
  have hp := h.toComparison.overhead_pos
  dsimp only [front]
  apply abs_le.mpr
  constructor <;> linarith only [hs,hd,hm,hh,he,mul_pos ha he,mul_pos hp (mul_pos ha he),
    mul_le_mul_of_nonneg_left hh hp.le]

theorem through (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u)
    (hw : Even S.D.n ∨ t ≤ B*S.length e d) :
    |S.stock e d t + S.mass e d t - 1| ≤ S.totalError C K L B * S.E e d := by
  have hf := mul_le_mul_of_nonneg_left (h.scale.eps_le.trans h.scale.le_E) h.front_pos.le
  have he := h.scale.E_pos
  rw [totalError,add_mul]
  rcases le_total t (-(B*S.length e d)) with ha|ha
  · exact le_add_of_nonneg_of_le (mul_pos h.tol_pos he).le
      ((h.initial_error hu ht ha).trans hf)
  rcases le_or_gt t (B*S.length e d) with hb|hb
  · exact le_add_of_le_of_nonneg (h.error hu ht.2 (abs_le.mpr ⟨ha,hb⟩)) (mul_pos h.front_pos he).le
  have hx := h.error hu (hb.le.trans ht.2) (abs_of_pos h.width).le
  have hd := h.drift (hw.resolve_right hb.not_ge) hu ht.2 hb.le
  rw [add_comm (S.tolerance C K L B * _)]
  exact (abs_sub_le _ _ _).trans (add_le_add (hd.trans hf) hx)

theorem hit_stock (ht : S.Hit e d t) (hw : Even S.D.n ∨ t ≤ B*S.length e d) :
    S.stock e d t ≤ S.hitResidual K L B * S.E e d := by
  have hx := Ioc_subset_Icc_self ht.1
  have hd := (h.toComparison.balance (.inl ht) ⟨hx.1,le_rfl⟩).data
  have hm : S.δ/2 ≤ S.m e d (S.D.X t) := by linarith only [hd.column,ht.size]
  have hu : S.M e d (S.D.X t)^S.D.p ≤ (S.innerCost K L B + S.outerCost K)*S.E e d := by
    rw [add_mul]
    by_cases ha : |t| ≤ B*S.length e d
    · exact le_add_of_le_of_nonneg ((h.size_inner (.inl ht) le_rfl ha).trans
        (mul_le_mul_of_nonneg_left (h.scale.prev_le.trans h.scale.le_E) h.inner_pos.le))
        (mul_pos h.outer_pos h.scale.E_pos).le
    have ha' : t ≤ -(B*S.length e d) ∨ Even S.D.n ∧ B*S.length e d ≤ t := by
      rw [abs_le] at ha
      rcases le_or_gt t (-(B*S.length e d)) with hl|hl
      · exact .inl hl
      have hh := not_le.mp (fun hh => ha ⟨hl.le,hh⟩)
      exact .inr ⟨hw.resolve_right hh.not_ge,hh.le⟩
    exact le_add_of_nonneg_of_le (mul_pos h.inner_pos h.scale.E_pos).le
      ((h.size_outer hx ha').trans
        (mul_le_mul_of_nonneg_left (h.scale.eps_le.trans h.scale.le_E) h.outer_pos.le))
  rw [stock,W,div_pow,hitResidual,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_pos (add_pos h.inner_pos h.outer_pos) h.scale.E_pos).le hu
    (pow_pos (half_pos h.stage.pos) _) (pow_le_pow_left₀ (half_pos h.stage.pos).le hm _)

theorem hit_mass (ht : S.Hit e d t) (hw : Even S.D.n ∨ t ≤ B*S.length e d) :
    |S.mass e d t - 1| ≤ S.accuracy C K L B * S.E e d := by
  have hx : t ∈ Icc (-S.T₁) t := ⟨ht.1.1.le,le_rfl⟩
  have hv := abs_le.mp (h.through (.inl ht) hx hw)
  have ha := h.hit_stock ht hw
  have hp := (h.stock_range (.inl ht) hx).1
  rw [accuracy,add_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem late_bound (hu : S.StopAt e d u) (ht : B*S.length e d ≤ u) :
    S.mass e d (B*S.length e d) ≤ 1 + S.tolerance C K L B * S.E e d := by
  have hx := (h.stock_range hu
    ⟨(neg_nonpos.mpr h.stage.length.le).trans h.width.le,ht⟩).1
  linarith only [hx,(abs_le.mp (h.error hu ht (abs_of_pos h.width).le)).2]

end Band
end Shot
end ReturnLaws
