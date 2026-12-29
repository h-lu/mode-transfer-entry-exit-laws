module

public import Statement
public import Proofs.OutgoingCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of the clock and displacement with the chosen exit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {a : Launch q n d} {u : Launch q n d × ℝ}

theorem density_eq {l : ℝ} (hl : 0 < l) (ha : a.2.1 = l⁻¹) :
    (l*t) • R.density σ (a,t) = R.excess (a.1,R.beam (a,σ*t)) := by
  let v := R.direction (a,σ*t)
  let z := input a.1 (R.beam (a,σ*t))
  let z₀ := input a.1 (0:Vec n)
  have he : z-z₀ = t • (0,0,0,σ • v,0) := by
    simp only [z,z₀,input,Prod.mk_sub_mk,sub_self,sub_zero,Prod.smul_mk,smul_zero,
      beam,v,smul_smul,mul_comm t σ]
  have hh := Layer.mean_apply R.smooth z z₀
  rw [he,map_smul] at hh
  unfold density
  dsimp only
  rw [ha,smul_smul,mul_comm l t,mul_assoc,mul_inv_cancel₀ hl.ne',mul_one]
  exact hh

namespace Hit
variable (h : R.Hit r M δ i x σ)
include h

theorem readout :
    let P := D i
    let Z := P.out δ x σ
    let f := fun s => (P.k x P.w₀ (Z.1 s) 0 - P.k₀ x,
      P.G x P.w₀ (Z.1 s) 0,P.F x P.w₀ (Z.1 s) 0)
    IntegrableOn f (Iic Z.2) ∧ (∫ s in Iic Z.2, f s) = R.total r δ σ (axis D i x) := by
  let a := axis D i x
  let f := fun t => R.density σ (a,t)
  have hc : ContinuousOn f (Icc 0 (R.level r δ σ a)) := by
    intro t ht
    have hh := h.size.along h.mem h.sign (show t ∈ Icc 0 r from ⟨ht.1,ht.2.trans h.root.1.2.le⟩)
    exact ((density_cd hh.valid).continuousAt.comp (f := fun t => (a,t))
      (by fun_prop)).continuousWithinAt
  refine exponential_integral h.rate (h.chosen.1 ▸ h.finish : Real.exp
    ((D i).lam x * ((D i).out δ x σ).2) = R.level r δ σ a) hc ?_
  intro s hs
  have hh := R.excess_actual h.index (h.side.entry.finish h.join_mem).1
    (left_mem_Icc.mpr R.radius.le) (mem_closedBall_self R.radius.le)
    (mem_closedBall_zero_iff.mpr ((h.reaches hs).trans h.tube.le))
  rw [h.follows hs] at hh
  rw [density_eq h.rate (by rfl),h.follows hs]
  exact hh

theorem shift :
    (D i).shiftOut δ x σ = (R.total r δ σ (axis D i x)).2.1 := by
  let L := (ContinuousLinearMap.fst ℝ (Vec d) (Vec n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec d × Vec n))
  rw [← h.readout.2]
  exact L.integral_comp_comm h.readout.1

theorem clock :
    (D i).Jout δ x σ = (R.total r δ σ (axis D i x)).1 := by
  rw [← h.readout.2]
  exact (ContinuousLinearMap.fst ℝ ℝ (Vec d × Vec n)).integral_comp_comm h.readout.1

end Hit

theorem Size.exit (h : R.Size r M) (hδ : 0 < δ) (hs : 2*δ < r) (hi : i ∈ K)
    (hC : 4*M^2 ≤ C) : (D i).ExitData δ C := by
  intro x hx σ hσ
  have hh : R.Hit r M δ i x σ := ⟨h,hδ,hs,hi,hx,hσ⟩
  refine ⟨hh.selected,hh.points_out,hh.chosen.1.trans_lt hh.negative,?_,
    fun _ hw => hh.unique hw hh.selected,hh.readout.1.snd.fst,hh.readout.1.fst⟩
  rw [hh.chosen.1]
  exact hh.time_error.trans (mul_le_mul_of_nonneg_right hC hδ.le)

theorem Size.integral (h : R.Size r M) (hδ : 0 < δ) (hs : 2*δ < r) (hi : i ∈ K) :
    (D i).FrozenIntegral δ := by
  intro x hx σ hσ _ s ht
  exact Hit.formula (R := R) ⟨h,hδ,hs,hi,hx,hσ⟩ ht

end Plant
end Passage
end ReturnLaws
