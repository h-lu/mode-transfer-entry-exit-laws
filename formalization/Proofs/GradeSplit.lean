module

public import Statement
public import Proofs.GradeLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The exact spectrum of the split physical matrix, including an empty lower group -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n m d g : ℕ} {A : Op n}

def rect (L : Vec d →L[ℝ] Vec n) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j => L (axis j) i

theorem rect_comp (L : Vec d →L[ℝ] Vec n) (E : Vec n →L[ℝ] Vec d) :
    mat (L.comp E) = rect L * rect E := by
  ext i j
  rw [mat_entry,ContinuousLinearMap.comp_apply,Matrix.mul_apply]
  let v := E (axis j)
  have hh := congrArg (fun z => coordinate i (L z)) (sum_axis v)
  rw [map_sum,map_sum] at hh
  refine hh.symm.trans ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem corner_det (L : Vec d →L[ℝ] Vec n) (E : Vec n →L[ℝ] Vec d)
    (h : ∀ v, E (L v) = v) (A : Op n) (t : ℝ) :
    (mat (1 + L.comp E * (t • 1 - A - 1) * L.comp E)).det =
      (mat ((E.comp A).comp L)).charpoly.eval t := by
  let D := t • (1:Op n) - A - 1
  let B := (E.comp D).comp (L.comp E)
  have ht : 1 + B.comp L = t • 1 - ((E.comp A).comp L) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [B,D,h]
  have he : L.comp E * D * L.comp E = L.comp B := rfl
  rw [he,mat_add,mat_one,rect_comp,Matrix.det_one_add_mul_comm,← rect_comp,
    ← mat_one,← mat_add,ht,mat_sub,mat_smul,mat_one,Matrix.eval_charpoly,Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal]


theorem block_identity (h : blockPart g A = A) (t : ℝ) :
    t • 1 - A = (1 + headProj n g * (t • 1 - A - 1) * headProj n g) *
      (1 + (1 - headProj n g) * (t • 1 - A - 1) * (1 - headProj n g)) := by
  let P := headProj n g
  let Q := 1-P
  let D := t • (1:Op n) - A - 1
  have hh : P * D * P + Q * D * Q = D := by
    change blockPart g (t • (1:Op n) - A - 1) = _
    have hb (x : ℝ) : blockPart g (x • (1:Op n)) = x • 1 := by
      have he : blockPart g (1:Op n) = 1 := by simp [blockPart]
      rw [show blockPart g (x • (1:Op n)) = x • blockPart g 1 from
        map_smul (Reduction.diagonal n g) x (1:Op n),he]
    have hi := hb 1
    rw [one_smul] at hi
    rw [block_sub,block_sub,hb,h,hi]
  have hz : P * D * P * (Q * D * Q) = 0 := by
    rw [mul_assoc,← mul_assoc P (Q * D),← mul_assoc P Q,show P*Q=0 from head_tail _ _,
      zero_mul,zero_mul,mul_zero]
  change _ = (1 + P * D * P) * (1 + Q * D * Q)
  rw [add_mul,one_mul,mul_add,mul_one,hz,add_zero,add_right_comm,add_assoc,hh,add_sub_cancel]

theorem cp_blocks (hg : g ≤ n) (h : blockPart g A = A) :
    cp A = cp (groupBlock g A) * cp (lowerBlock g A) := by
  have he : (mat A).charpoly =
      (mat (groupBlock g A)).charpoly * (mat (lowerBlock g A)).charpoly := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,← mat_one,
      ← mat_smul,← mat_sub,block_identity h,mat_mul,Matrix.det_mul (mat _) (mat _)]
    rw [eval_mul,groupBlock,lowerBlock,
      ← corner_det (insertAt n g 0) (extractAt g n 0) (extract_insert (by omega)),
      ← corner_det (insertAt n (n-g) g) (extractAt (n-g) n g) (extract_insert (by omega)),
      ← complement]
    rfl
  simp only [cp,Matrix.charpoly_map,he,Polynomial.map_mul]


theorem Separated.absc_eq (h : Separated g A) (hg : g ≤ n) (h₀ : 0 < g)
    (hb : blockPart g A = A) : absc A = absc (groupBlock g A) := by
  obtain ⟨z,hz,he⟩ := absc_attained h₀ (groupBlock g A)
  obtain ⟨w,hw,hu⟩ := absc_attained (h₀.trans_le hg) A
  rw [← hu]
  rw [cp_blocks hg hb,eval_mul] at hw
  refine le_antisymm ?_ ?_
  · rcases mul_eq_zero.mp hw with hw|hw
    · exact re_le_absc hw
    rw [← he]
    exact (h z hz w hw).le
  rw [hu,← he]
  exact re_le_absc (by rw [cp_blocks hg hb,eval_mul,hz,zero_mul])

theorem Separated.leader (h : Separated g A) (hg : g ≤ n)
    (hb : blockPart g A = A) {l : ℝ} (hl : Leader (groupBlock g A) l 0) :
    Leader A l 0 := by
  have hh : Below (lowerBlock g A) l := h _ hl.root
  have hn : ¬IsRoot (cp (lowerBlock g A)) (l:ℂ) := fun he => (lt_irrefl l) (hh _ he)
  have hne : cp A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [cp_blocks hg hb] at hne
  rw [Leader,cp_blocks hg hb,rootMultiplicity_mul hne,hl.1,rootMultiplicity_eq_zero hn,add_zero]
  refine ⟨rfl,fun z hz hne' => ?_⟩
  rw [eval_mul] at hz
  rcases mul_eq_zero.mp hz with ht|ht
  · exact hl.2 z ht hne'
  rw [sub_zero]
  exact hh z ht

end ReturnLaws
