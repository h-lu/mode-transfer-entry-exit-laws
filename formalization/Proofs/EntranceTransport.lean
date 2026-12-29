module

public import Statement
public import Proofs.EntranceSource

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport of the adjusted vector and recovery of the signed incident coefficient -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable {B N : ℝ}

open Arc

theorem adjusted_end (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Ioc 0 (H.r/2)) (hl : (D i).Short X l)
    (hM : (D i).LinearStage X δ e M N) (hr : (D i).Rate e 1)
    (hc : 0 < C) (hη : 0 < η)
    (hs : ∀ x ∈ (D i).early l, ‖weighted e (D i).S (F.sourceTail i δ e) x‖ ≤
        C*e*Real.exp (-η*((x-(D i).a)/e))) :
    let P := D i
    let U := plain P X δ e (P.a+l) P.a
    ‖weighted e P.S (F.adjusted i δ e) (P.a+l) - P.incident δ • U (P.r P.a)‖ ≤
      LinearStage.bound M*C*e/η := by
  let P := D i
  have ht := hl.start_mem.1
  have hm := LinearStage.positive hM.data.pos
  have hh := hl.regular (R.base.entry _ hi)
  have ha : weighted e P.S (F.adjusted i δ e) P.a = P.incident δ • P.r P.a := by
    simp [weighted,S,P,F.adjusted_initial]
  have hd := F.adjusted_driven hi hδ hx hl he
  intro P' U
  rw [← map_smul,← ha]
  apply hd.decreasing ht he.1 hη (mul_nonneg (mul_pos hm hc).le he.1.le)
    (fun _ hu => hr.S_diff (hh hu).1 (hh (right_mem_Icc.mpr ht)).1)
  intro x hu
  have hv := hM.uniform hu.2 ((Icc_subset_Icc_left hu.1).trans hh)
  exact (ContinuousLinearMap.le_of_opNorm_le _ hv _).trans
    ((mul_le_mul_of_nonneg_left (hs _ hu) hm.le).trans_eq (by ring))

theorem projection_zero (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Ioc 0 (H.r/2)) (hl : (D i).Short X l)
    (hM : (D i).LinearStage X δ e M N) (hr : (D i).Rate e 1)
    (hc : 0 < C) (hη : 0 < η) (ha : F.Agrees i δ e l W Y)
    (hb : |(D i).incident δ| ≤ B)
    (hs : ∀ x ∈ (D i).early l, ‖weighted e (D i).S (F.sourceTail i δ e) x‖ ≤
        C*e*Real.exp (-η*((x-(D i).a)/e)))
    (ht : ‖Real.exp (-(D i).S ((D i).a+l)/e) • F.initialTail i δ (l/e)‖ ≤ e) :
    let P := D i
    ‖weighted e P.S Y (P.a+l) - P.incident δ • P.regularMap δ (P.a+l) P.a (P.r P.a)‖ ≤
      (1+LinearStage.bound M*C/η+B*endCost M)*e := by
  let P := D i
  let x := P.a+l
  have hz : ‖weighted e P.S Y x - weighted e P.S (F.adjusted i δ e) x‖ ≤ e := by
    have hv := (ha.read he.1 (right_mem_Icc.mpr hl.start_mem.1)).2
    simp only [P,x,weighted,adjusted,← smul_sub,hv,sub_sub_cancel,add_sub_cancel_left]
    exact ht
  have hd := F.adjusted_end hi hδ hx he hl hM hr hc hη hs
  have hp := hl.regular (R.base.entry _ hi)
  obtain ⟨J,hJ,hV,_,hL,_⟩ := hM.piece (lt_add_of_pos_right _ hl.pos) hp
  have hu := hJ.leading
  rw [hL,hV] at hu
  have hj : ‖P.incident δ • plain P X δ e x P.a (P.r P.a) -
      P.incident δ • P.regularMap δ x P.a (P.r P.a)‖ ≤ B*(endCost M*e) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb hu (norm_nonneg _) ((abs_nonneg _).trans hb)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hz hd)) hj).trans_eq (by ring))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
