module

public import Statement
public import Proofs.LeaderTube

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Coordinate tests at the two extreme lines -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n : ℕ} {A B : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}
namespace Spectral
variable {i : Fin n}

@[simp] theorem axis_self (i : Fin n) : axis i i = 1 := by
  change coordinate i (axis i) = 1
  rw [coord_axis,ite_eq_left rfl]

def colTest (i : Fin n) : Test n :=
  (coordinate i).comp (ContinuousLinearMap.fst ℝ (Vec n) (Row n))

def rowTest (i : Fin n) : Test n :=
  (ContinuousLinearMap.apply ℝ ℝ (axis i)).comp (ContinuousLinearMap.snd ℝ (Vec n) (Row n))

theorem col_eq (i : Fin n) (z : Pair n) : colTest i z = coordinate i z.1 := rfl
theorem row_eq (i : Fin n) (z : Pair n) : rowTest i z = z.2 (axis i) := rfl

theorem left (hl : Leader A l 0) (hv : A (axis i) = l • axis i) :
    Good (colTest i) A 0 ∧ (choose (colTest i) A).1 = axis i := by
  let w := partner A l (axis i) (coordinate i)
  have he : EigenLine A l (axis i) w := hl.has_partner hv (by simp)
  have hs : Selected (colTest i) A (axis i,w) :=
    ⟨by rw [hl.absc_eq]; exact ⟨he,norm_axis _⟩,by simp [col_eq]⟩
  have hg : Good (colTest i) A 0 := ⟨by rw [hl.absc_eq]; exact hl,_,hs⟩
  exact ⟨hg,congrArg Prod.fst (hs.unique hg.1 hg.selected)⟩

theorem row_paired (hl : Leader A l 0) (hu : u.comp A = l • u) (hn : u ≠ 0) :
    ∃ v, EigenLine A l v u := by
  obtain ⟨v,w,hp⟩ := hl.pair
  have ht := hp.pairing hl hp.1 hu hp.ne hn
  have hv := hp.rescale (inv_ne_zero ht)
  rw [inv_inv,← hp.row_eq hl hu] at hv
  exact ⟨_,hv⟩

theorem right (hl : Leader A l 0)
    (hu : (coordinate i).comp A = l • coordinate i) :
    Good (rowTest i) A 0 ∧ ∃ c : ℝ, 0 < c ∧ (choose (rowTest i) A).2 = c • coordinate i := by
  have hn : coordinate i ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (axis i)
    simp at hh
  obtain ⟨v,hv⟩ := row_paired hl hu hn
  have hc := norm_pos_iff.mpr hv.ne
  have hs : Selected (rowTest i) A (‖v‖⁻¹ • v,‖v‖ • coordinate i) :=
    ⟨by rw [hl.absc_eq]; exact hv.normalize,by simpa [row_eq] using hc⟩
  have hg : Good (rowTest i) A 0 := ⟨by rw [hl.absc_eq]; exact hl,_,hs⟩
  exact ⟨hg,‖v‖,hc,congrArg Prod.snd (hs.unique hg.1 hg.selected)⟩
end Spectral
end ReturnLaws
