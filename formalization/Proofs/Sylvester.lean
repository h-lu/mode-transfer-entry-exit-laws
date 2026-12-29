module

public import Statement
public import Proofs.Coprime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A smooth real solver for the two off-diagonal equations -/

set_option synthInstance.maxHeartbeats 200000
variable {n g : ℕ}

theorem inversePair_iff {T : Op n} : InversePair T T.inverse ↔ T.IsInvertible := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact .of_inverse (g := T.inverse) h₁ h₂
  · rintro ⟨e,rfl⟩
    rw [ContinuousLinearMap.inverse_equiv]
    constructor <;> ext v <;> simp

namespace Reduction

def diagonal (n g : ℕ) : Op n →L[ℝ] Op n :=
  let P := headProj n g
  let L := ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)
  (L.flip P).comp (L P) + (L.flip (1-P)).comp (L (1-P))

@[simp] theorem diagonal_apply (g : ℕ) (X : Op n) :
    diagonal n g X = blockPart g X := rfl

/-- Diagonal part of the unknown plus off-diagonal part of the commutator. -/
def system (g : ℕ) (H : Op n) : Op n →L[ℝ] Op n :=
  let L := ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)
  diagonal n g + (1-diagonal n g) * (L H - L.flip H)

theorem system_apply (g : ℕ) (H X : Op n) :
    system g H X = blockPart g X +
      ((H*X-X*H) - blockPart g (H*X-X*H)) := rfl

private theorem smooth_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) (L : E →L[ℝ] E →L[ℝ] E) :
    ContDiff ℝ ∞ (fun H => D + (1-D) * (L H - L.flip H)) :=
  contDiff_const.add (contDiff_const.mul (L.contDiff.sub L.flip.contDiff))

theorem smooth_system (g : ℕ) : ContDiff ℝ ∞ (system g (n := n)) :=
  smooth_affine (diagonal n g) (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n))

theorem system_eq (g : ℕ) (H U X : Op n) :
    Sylvester g H U X ↔ system g H X = blockPart g U - U := by
  rw [system_apply]
  unfold Sylvester
  simp only [block_sub,block_add]
  constructor
  · rintro ⟨h,h'⟩
    rw [h]
    apply sub_eq_zero.mp
    convert congrArg Neg.neg (sub_eq_zero.mpr h') using 1 <;> abel
  · intro h
    have hd := congrArg (blockPart g) h
    simp only [block_add,block_sub,block_idem,sub_self,add_zero] at hd
    refine ⟨hd,?_⟩
    rw [hd] at h
    apply sub_eq_zero.mp
    convert congrArg Neg.neg (sub_eq_zero.mpr h) using 1 <;> abel


theorem invertible_of_trivial_kernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →L[ℝ] E) (hf : ∀ x, f x = 0 → x = 0) :
    f.IsInvertible := by
  have hi : Function.Injective f.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hf)
  exact ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem system_invertible {H : Op n} (hg : g ≤ n) (h : Separated g H) :
    (system g H).IsInvertible := by
  apply invertible_of_trivial_kernel
  intro Y hY
  have hy := (system_eq g H 0 Y).2 (by simpa)
  simp only [Sylvester,zero_add] at hy
  exact h.homogeneous hg hy.1 hy.2

theorem solve_iff {H : Op n} (h : (system g H).IsInvertible) (U X : Op n) :
    Sylvester g H U X ↔ X = (system g H).inverse (blockPart g U - U) := by
  rw [system_eq,eq_comm (a := X),h.inverse_apply_eq,eq_comm]

theorem syl_eq {H : Op n} (h : (system g H).IsInvertible) (U : Op n) :
    syl g H U = (system g H).inverse (blockPart g U - U) :=
  (solve_iff h U _).mp (Classical.epsilon_spec ⟨_,(solve_iff h U _).mpr rfl⟩)

theorem solve_unique {H : Op n} (hg : g ≤ n) (h : Separated g H) (U : Op n) :
    Sylvester g H U (syl g H U) ∧ ∀ X, Sylvester g H U X → X = syl g H U := by
  have hi := system_invertible hg h
  simp only [solve_iff hi,syl_eq hi]
  exact ⟨trivial,fun _ hX => hX⟩


theorem syl_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H U : E → Op n} {p : E} (hi : (system g (H p)).IsInvertible)
    (hH : ContDiffAt ℝ ∞ H p) (hU : ContDiffAt ℝ ∞ U p) :
    ContDiffAt ℝ ∞ (fun x => syl g (H x) (U x)) p := by
  have hL : ContDiffAt ℝ ∞ (system g ∘ H) p := (smooth_system g).contDiffAt.comp p hH
  have hD : ContDiffAt ℝ ∞ (fun x => blockPart g (U x) - U x) p :=
    ((diagonal n g).contDiff.contDiffAt.comp p hU).sub hU
  have hI₀ : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ)) ((system g ∘ H) p) :=
    hi.contDiffAt_map_inverse
  have hI : ContDiffAt ℝ ∞ (fun x => (system g (H x)).inverse) p :=
    hI₀.comp p hL
  apply (hI.clm_apply hD).congr_of_eventuallyEq
  filter_upwards [hL.continuousAt.eventually hi.eventually_nhds] with x hx
  exact syl_eq hx (U x)

end Reduction
end ReturnLaws

