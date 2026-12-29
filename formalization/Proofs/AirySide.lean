module

public import Statement
public import Proofs.AiryTurns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Oriented intervals with a single turning point -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

/-- One of the two closed half intervals, cut at a point strictly inside
the oscillatory region. σ gives the sign of the increasing-coordinate derivative. -/
structure Side (a b : ℝ) (𝒦 : Set (ℝ → ℝ)) where
  start : Member a b 𝒦 → ℝ
  stop : Member a b 𝒦 → ℝ
  turn : Member a b 𝒦 → ℝ
  σ : ℝ
  sign : σ = -1 ∨ σ = 1
  cs : Continuous start
  ct : Continuous stop
  cr : Continuous turn
  inside : ∀ i : Member a b 𝒦, a ≤ start i ∧ start i < turn i ∧ turn i < stop i ∧ stop i ≤ b
  root : ∀ i : Member a b 𝒦, i.Q (turn i) = 0
  simple : ∀ i : Member a b 𝒦, deriv i.Q (turn i) ≠ 0
  oriented : ∀ i : Member a b 𝒦, ∀ x ∈ Icc (start i) (stop i), x ≠ turn i → 0 < σ * (x-turn i) * i.Q x

def leftSide (a b : ℝ) (𝒦 : Set (ℝ → ℝ)) : Side a b 𝒦 where
  start := fun _ => a
  stop := Member.mid
  turn := Member.l
  σ := -1
  sign := .inl rfl
  cs := continuous_const
  ct := Member.mid_cont
  cr := Member.left_cont
  inside := fun i => ⟨le_rfl,i.left,i.mid_between.1,(i.interior i.mid_between).2⟩
  root := Member.zero_l
  simple := Member.simple_l
  oriented := by
    intro i x hx he
    change x ≠ i.l at he
    rw [neg_one_mul,neg_sub]
    rcases lt_or_gt_of_ne he with hl|hl
    · exact mul_pos (sub_pos.mpr hl) (i.positive (.inl ⟨hx.1,hl⟩))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hl)
      (i.negative ⟨hl,hx.2.trans_lt i.mid_between.2⟩)

def rightSide (a b : ℝ) (𝒦 : Set (ℝ → ℝ)) : Side a b 𝒦 where
  start := Member.mid
  stop := fun _ => b
  turn := Member.r
  σ := 1
  sign := .inr rfl
  cs := Member.mid_cont
  ct := continuous_const
  cr := Member.right_cont
  inside := fun i => ⟨(i.interior i.mid_between).1,i.mid_between.2,i.right,le_rfl⟩
  root := Member.zero_r
  simple := Member.simple_r
  oriented := by
    intro i x hx he
    change x ≠ i.r at he
    rw [one_mul]
    rcases lt_or_gt_of_ne he with hl|hl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl)
        (i.negative ⟨i.mid_between.1.trans_le hx.1,hl⟩)
    exact mul_pos (sub_pos.mpr hl) (i.positive (.inr ⟨hl,hx.2⟩))

namespace Side
variable (S : Side a b 𝒦) (i : (Member a b 𝒦))
def span (i : (Member a b 𝒦)) := Icc (S.start i) (S.stop i)
def tube : Set ((Member a b 𝒦) × ℝ) := {p | p.2 ∈ S.span p.1}

theorem left : S.start i < S.turn i := (S.inside i).2.1
theorem right : S.turn i < S.stop i := (S.inside i).2.2.1
theorem ordered : S.start i < S.stop i := (S.left i).trans (S.right i)
theorem inner : S.turn i ∈ Ioo a b :=
  ⟨(S.inside i).1.trans_lt (S.left i),(S.right i).trans_le (S.inside i).2.2.2⟩
theorem sub : S.span i ⊆ Icc a b := Icc_subset_Icc (S.inside i).1 (S.inside i).2.2.2
theorem center : S.turn i ∈ S.span i := ⟨(S.left i).le,(S.right i).le⟩
theorem first : S.start i ∈ S.span i := left_mem_Icc.mpr (S.ordered i).le
theorem last : S.stop i ∈ S.span i := right_mem_Icc.mpr (S.ordered i).le
theorem square : S.σ^2 = 1 := by rcases S.sign with h|h <;> rw [h] <;> norm_num
theorem abs_sign : |S.σ| = 1 := by rcases S.sign with h|h <;> rw [h] <;> norm_num

theorem compact [CompactSpace (Member a b 𝒦)] : IsCompact S.tube := by
  have hl := isClosed_le (S.cs.comp (continuous_fst (Y := ℝ))) continuous_snd
  have hr := isClosed_le (continuous_snd (Y := ℝ)) (S.ct.comp continuous_fst)
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset (hl.inter hr)
    fun p hp => ⟨mem_univ _,S.sub _ hp⟩

end Side

end Airy
end ReturnLaws
