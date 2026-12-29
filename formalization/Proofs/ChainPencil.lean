module

public import Statement
public import Proofs.ChainPower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Identification of the two limiting pencils -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}

theorem Short.count_max (hs : G.Short k a b) (i p : Fin g) :
    G.count i p = k ↔ G.level i = k-1 ∧ G.level p = 0 := by
  have hh := hs.level i
  have hh' := hs.order
  unfold count
  omega

theorem Short.window_load (hs : G.Short k a b) (i p : Fin g) :
    G.loading k 1 (gradeOrder k) 0 G.c i p =
      if G.level i = k-1 ∧ G.level p = 0 then G.jetVal (gradeOrder k) 1 i p G.c else 0 := by
  have hk := hs.order
  have hc := hs.count_le i p
  unfold loading
  rw [Finset.sum_eq_single_of_mem 0 (by simp [gradeOrder])]
  · simp only [← hs.count_max]
    by_cases he : G.count i p = k
    · have hx : G.excess i p = 0 := by unfold excess; unfold count at he; omega
      simp [he,degree,hx]
    have hh : G.degree k 1 (0+1) i p ≠ 0 := by simp only [degree,one_mul]; omega
    rw [zero_pow hh,zero_mul,ite_eq_right he]
  intro j _ hj
  have hl : k < (j+1)*k := by rw [Nat.add_mul,one_mul]; exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hj) hk)
  have hh : G.degree k 1 (j+1) i p ≠ 0 := by simp only [degree,one_mul]; omega
  rw [zero_pow hh,zero_mul]

theorem Short.window_pencil (hs : G.Short k a b) (hk : 3 ≤ k) :
    G.modelLimit k 1 (gradeOrder k) = G.pencil k := by
  ext1 t
  rw [(hs.powers hk _).limit_eq,pencil,pencilPart,moving,zero_pow one_ne_zero]
  congr 2
  exact congrArg op (funext fun i => funext fun p => hs.window_load i p)

namespace Chain
variable {G : Graded n k 0} (hc : G.Chain m a b)
include hc

theorem short : G.Short k a b := hc.2.2.2.1
theorem length : 3 ≤ k := hc.1
theorem corner_ne : G.corner m ≠ 0 := hc.2.2.2.2.1
theorem levels : ∀ i, G.level i = i.val := hc.2.2.2.2.2.1
theorem strict : StrictMono (fun i => G.slope i G.c) := hc.2.2.2.2.2.2.1
theorem unit (hx : x ∈ Icc a b) : G.U x = shiftMatrix k := (hc.2.2.2.2.2.2.2 _ hx).1
theorem diag (hx : x ∈ Icc a b) {i p : Fin k} (h : i ≠ p) : mat (G.D₀ x) i p = 0 :=
  (hc.2.2.2.2.2.2.2 _ hx).2.1 i p h

theorem lo : G.lo.val = 0 := hc.short.1.2.2.2.1
theorem hi : G.hi.val+1 = k := hc.short.1.2.2.2.2.1

theorem super (hx : x ∈ Icc a b) (r : ℝ) : G.upper r x = shiftMatrix k := by
  apply mat_injective
  ext i p
  simp only [upper,mat_op,Matrix.of_apply,hc.levels,hc.unit hx,shiftMatrix]
  split_ifs with h h'
  · rw [show p.val-i.val-1=0 by omega,pow_zero,one_mul]
  · rw [mul_zero]
  · omega
  · rfl

theorem load_corner :
    G.loading k m (chainOrder k m) 0 G.c G.hi G.lo = G.corner m := by
  have hm := hc.2.1
  have hk := hc.short.order
  have hi : G.count G.hi G.lo = k := by
    rw [count,hc.levels,hc.levels,hc.lo]
    have := hc.hi
    omega
  have hu : G.excess G.hi G.lo = 0 := by rw [excess,hc.levels,hc.lo]; omega
  unfold loading
  rw [Finset.sum_eq_single_of_mem (m-1) (by rw [Finset.mem_range,chainOrder]; omega)]
  · simp only [degree,hi,hu,Nat.sub_add_cancel hm,mul_zero,add_zero,tsub_self,pow_zero,one_mul]
    rfl
  intro j _ hj
  rcases lt_or_gt_of_ne hj with h|h
  · have hh := (hc.2.2.2.2.2.2.2 _ (Ioo_subset_Icc_self hc.short.center)).2.2.1
      (j+1) ⟨by omega,by omega⟩
    change G.jetVal (chainOrder k m) (j+1) G.hi G.lo G.c = 0 at hh
    rw [hh,mul_zero]
  have hl : m*k < (j+1)*k := Nat.mul_lt_mul_of_pos_right (by omega) hk
  rw [degree,hi,zero_pow (by omega),zero_mul]


theorem load_other {i p : Fin k} (hne : (i,p) ≠ (G.hi,G.lo)) :
    G.loading k m (chainOrder k m) 0 G.c i p = 0 := by
  unfold loading
  refine Finset.sum_eq_zero (fun j hj => ?_)
  by_cases hd : m*G.count i p < (j+1)*k
  · rw [zero_pow (by unfold degree; omega : G.degree k m (j+1) i p ≠ 0),zero_mul]
  have hlk : k ≤ m*G.count i p :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans (le_of_not_gt hd)
  rw [count,hc.levels,hc.levels] at hlk hd
  have hlt : p.val < i.val := by
    by_contra hn
    have hu := Nat.mul_le_mul_left m (show 1+i.val-p.val ≤ 1 by omega)
    have := hc.2.2.1
    omega
  rw [show 1+i.val-p.val = i.val-p.val+1 by omega] at hd
  have hh := (hc.2.2.2.2.2.2.2 _ (Ioo_subset_Icc_self hc.short.center)).2.2.2
    i p hlt hne (j+1) ⟨Nat.succ_pos _,Finset.mem_range.mp hj⟩ (le_of_not_gt hd)
  change G.jetVal (chainOrder k m) (j+1) i p G.c = 0 at hh
  rw [hh,mul_zero]

theorem load_matrix :
    op (G.loading k m (chainOrder k m) 0 G.c) =
      G.corner m • outer (axis G.hi) (coordinate G.lo) := by
  apply mat_injective
  ext i p
  rw [mat_op,Matrix.of_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,mat_entry,outer,
    ContinuousLinearMap.smulRight_apply]
  by_cases h : (i,p) = (G.hi,G.lo)
  · simp only [Prod.mk.injEq] at h
    simp [h.1,h.2,hc.load_corner,axis]
  rw [hc.load_other h]
  by_cases hu : i = G.hi
  · have hv : p ≠ G.lo := fun he => h (by rw [hu,he])
    simp [axis,hv.symm]
  by_cases hv : p = G.lo
  · simp [axis,hv,Ne.symm hu]
  simp [axis,Ne.symm hv]

theorem pencil : G.modelLimit k m (chainOrder k m) = G.circle m := by
  ext1 t
  rw [hc.powers.limit_eq,moving,hc.super (Ioo_subset_Icc_self hc.short.center),hc.load_matrix,
    circle,add_assoc]

end Chain

end Graded
end ReturnLaws
