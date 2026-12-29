module

public import Statement
public import Proofs.Blocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Rectangular coordinate inclusions and complementary projections -/

set_option synthInstance.maxHeartbeats 160000
variable {n d o g : ℕ}

@[simp] theorem coordinate_apply (i : Fin n) (v : Vec n) :
    coordinate i v = v i := rfl

@[simp] theorem elementary_apply (i : Fin n) (j : Fin d) (v : Vec d) (k : Fin n) :
    elementary i j v k = if k = i then v j else 0 := by
  simp [elementary,axis,PiLp.single_apply]

theorem insert_entry (v : Vec d) (j : Fin n) (o : ℕ) :
    insertAt n d o v j = ∑ i : Fin d, if i.val + o = j.val then v i else 0 := by
  change coordinate j (insertAt n d o v) = _
  simp only [insertAt,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · split <;> simp
  · intro b _ hb
    split <;> simp [Ne.symm hb]
  · simp

theorem extract_entry (v : Vec n) (i : Fin d) (o : ℕ) :
    extractAt d n o v i = ∑ j : Fin n, if i.val + o = j.val then v j else 0 := by
  change coordinate i (extractAt d n o v) = _
  simp only [extractAt,sum_apply,map_sum]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    split <;> simp [Ne.symm hb]
  · simp


theorem insert_inside (v : Vec d) {i : Fin d} {j : Fin n} (h : i.val + o = j.val) :
    insertAt n d o v j = v i := by
  rw [insert_entry,Finset.sum_eq_single i]
  · exact ite_eq_left h
  · intro k _ hk
    exact ite_eq_right (by omega)
  · simp

theorem insert_outside (v : Vec d) {j : Fin n} (h : j.val < o ∨ d + o ≤ j.val) :
    insertAt n d o v j = 0 := by
  rw [insert_entry]
  exact Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega))

theorem extract_inside (v : Vec n) {i : Fin d} {j : Fin n} (h : i.val + o = j.val) :
    extractAt d n o v i = v j := by
  rw [extract_entry,Finset.sum_eq_single j]
  · exact ite_eq_left h
  · intro k _ hk
    exact ite_eq_right (by omega)
  · simp

theorem extract_insert (h : d + o ≤ n) (v : Vec d) :
    extractAt d n o (insertAt n d o v) = v := by
  ext i
  have h' : i.val + o = (⟨i.val + o, by omega⟩ : Fin n).val := rfl
  rw [extract_inside _ h', insert_inside _ h']

theorem head_entry (g : ℕ) (v : Vec n) (i : Fin n) :
    headProj n g v i = if i.val < g then v i else 0 := by
  unfold headProj
  rw [ContinuousLinearMap.comp_apply]
  split
  · rename_i h
    have h' : (⟨i.val,h⟩ : Fin g).val + 0 = i.val := rfl
    rw [insert_inside _ h',extract_inside _ h']
  · exact insert_outside _ (by omega)

theorem complement (n g : ℕ) :
    1 - headProj n g = (insertAt n (n-g) g).comp (extractAt (n-g) n g) := by
  ext v i
  simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply,
    head_entry,ContinuousLinearMap.comp_apply]
  split
  · rw [sub_self,insert_outside _ (by omega)]
  · have h' : (⟨i.val - g,by omega⟩ : Fin (n-g)).val + g = i.val := by simp; omega
    rw [sub_zero,insert_inside _ h',extract_inside _ h']

@[simp] theorem head_sq (n g : ℕ) : headProj n g * headProj n g = headProj n g := by
  ext v i
  by_cases h : i.val < g <;> simp [head_entry,h]


@[simp] theorem head_tail (n g : ℕ) :
    headProj n g * (1-headProj n g) = 0 := by
  rw [mul_sub,head_sq,mul_one,sub_self]

@[simp] theorem tail_head (n g : ℕ) :
    (1-headProj n g) * headProj n g = 0 := by
  rw [sub_mul,head_sq,one_mul,sub_self]

@[simp] theorem tail_sq (n g : ℕ) :
    (1-headProj n g) * (1-headProj n g) = 1-headProj n g := by
  rw [mul_sub,tail_head,mul_one,sub_zero]

@[simp] theorem block_zero (g : ℕ) : blockPart g (0 : Op n) = 0 := by
  simp [blockPart]

theorem block_add (g : ℕ) (A B : Op n) :
    blockPart g (A+B) = blockPart g A + blockPart g B := by
  simp only [blockPart,mul_add,add_mul]
  abel

theorem block_sub (g : ℕ) (A B : Op n) :
    blockPart g (A-B) = blockPart g A - blockPart g B := by
  simp only [blockPart,mul_sub,sub_mul]
  abel

theorem head_corner (g : ℕ) (A : Op n) :
    headProj n g * blockPart g A = headProj n g * A * headProj n g := by
  simp only [blockPart,mul_add,← mul_assoc,head_sq,head_tail,zero_mul,add_zero]

theorem tail_corner (g : ℕ) (A : Op n) :
    (1-headProj n g) * blockPart g A = (1-headProj n g) * A * (1-headProj n g) := by
  simp only [blockPart,mul_add,← mul_assoc,tail_sq,tail_head,zero_mul,zero_add]

@[simp] theorem block_idem (g : ℕ) (A : Op n) :
    blockPart g (blockPart g A) = blockPart g A := by
  change headProj n g * blockPart g A * headProj n g +
      (1-headProj n g) * blockPart g A * (1-headProj n g) = _
  rw [head_corner,tail_corner,mul_assoc _ (headProj n g),head_sq,
    mul_assoc _ (1-headProj n g),tail_sq]
  rfl

theorem split_all (g : ℕ) (A : Op n) :
    A = blockPart g A + headProj n g * A * (1-headProj n g) +
      (1-headProj n g) * A * headProj n g := by
  simp only [blockPart,sub_mul,mul_sub,one_mul,mul_one]
  abel


theorem block_comm {A : Op n} (hA : blockPart g A = A) :
    headProj n g * A = A * headProj n g := by
  rw [← hA,head_corner]
  conv => rhs; unfold blockPart
  simp only [add_mul,mul_assoc,head_sq,tail_head,mul_zero,add_zero]

theorem off_comm {X : Op n} (hX : blockPart g X = 0) :
    headProj n g * X = X * (1-headProj n g) := by
  have h₁ := head_corner g X
  have h₂ := tail_corner g X
  rw [hX,mul_zero] at h₁ h₂
  rw [sub_mul,one_mul,sub_mul,mul_sub _ 1 (headProj n g),mul_sub _ 1 (headProj n g),
    ← h₁,sub_zero,mul_one,mul_one] at h₂
  rw [mul_sub,mul_one]
  exact (sub_eq_zero.mp h₂.symm).symm

end ReturnLaws

