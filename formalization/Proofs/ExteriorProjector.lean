module

public import Statement
public import Proofs.LeaderChoice
public import Proofs.MovingFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The intrinsic leading projection and its stabilized generator -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Spectral
variable {v : Vec n} {w : Row n}

def unitPair (A : Op n) := Classical.epsilon (fun z : Pair n => UnitLine A (absc A) z.1 z.2)
def projector (A : Op n) := outer (unitPair A).1 (unitPair A).2
def stable (A : Op n) := damp A (absc A) (unitPair A).1 (unitPair A).2

theorem unit_pair (ha : Leader A (absc A) 0) :
    UnitLine A (absc A) (unitPair A).1 (unitPair A).2 := by
  obtain ⟨v,w,hv⟩ := ha.pair
  exact Classical.epsilon_spec (p := fun z : Pair n => UnitLine A (absc A) z.1 z.2)
    (show ∃ z : Pair n, UnitLine A (absc A) z.1 z.2 from ⟨(‖v‖⁻¹ • v,‖v‖ • w),hv.normalize⟩)

theorem test_at (ha : Leader A (absc A) 0) : ∃ φ, Good φ A 0 := by
  have hh := unit_pair ha
  let φ := (unitPair A).2.comp (ContinuousLinearMap.fst ℝ (Vec n) (Row n))
  exact ⟨φ,ha,unitPair A,hh,show 0 < (unitPair A).2 (unitPair A).1 by rw [hh.1.2.2]; exact one_pos⟩

theorem tested_near {φ : Test n} (ht : Good φ A 0) : ∀ᶠ B in 𝓝 A, Good φ B 0 := by
  obtain ⟨δ,hδ,hh⟩ := ht.local_choice.2
  exact hh.mono fun _ h => h.mono hδ.le

theorem projector_eq (ha : Leader A (absc A) 0) (hv : UnitLine A (absc A) v w) :
    projector A = outer v w := by
  rcases hv.alternatives ha (unit_pair ha) with h|h
  · change unitPair A = (v,w) at h
    rw [projector,h]
  change unitPair A = -(v,w) at h
  rw [projector,h]
  apply ContinuousLinearMap.ext
  intro z
  simp [outer]

theorem projector_sq (ha : Leader A (absc A) 0) :
    projector A * projector A = projector A := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [projector,mul_apply_eq_comp,outer,ContinuousLinearMap.smulRight_apply,map_smul,
    (unit_pair ha).1.2.2,one_smul]

theorem projector_cd (ha : Leader A (absc A) 0) : ContDiffAt ℝ ∞ projector A := by
  obtain ⟨φ,ht⟩ := test_at ha
  have hd := ht.local_choice.1
  apply (cd_outer hd.snd hd.fst).congr_of_eventuallyEq
  exact (tested_near ht).mono fun _ hb => projector_eq hb.1 hb.selected.1

theorem stable_cd (ha : Leader A (absc A) 0) :
    ContDiffAt ℝ ∞ stable A ∧ Below (stable A) 0 :=
  ⟨(contDiffAt_id.sub (projector_cd ha)).sub (ha.smooth.smul contDiffAt_const),
    ha.damped (unit_pair ha).1⟩

end Window
end ReturnLaws
