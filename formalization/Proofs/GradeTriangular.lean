module

public import Statement
public import Proofs.LeaderChoice

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Block triangularity in an arbitrary ordering of the levels -/

theorem cp_triangular {n : ℕ} (level : Fin n → ℕ) {A B : Op n}
    (he : ∀ i j, level j ≤ level i → mat A i j = mat B i j)
    (hz : ∀ i j, level j < level i → mat B i j = 0) : cp A = cp B := by
  rw [cp,cp,Matrix.charpoly,Matrix.charpoly,Matrix.det_apply',Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hi : ∀ i, level (σ i) ≤ level i
  · have hu (i) : level i ≤ level (σ i) := by
      by_contra! hh
      have ht := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => level (σ j))
        (g := level) (fun j _ => hi j) ⟨i,Finset.mem_univ _,hh⟩
      exact (Equiv.sum_comp σ level).not_lt ht
    apply Finset.prod_congr rfl
    intro i _
    simp only [Matrix.charmatrix_apply,Matrix.map_apply,he _ _ (hu i)]
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  have hn : σ i ≠ i := fun h => (lt_irrefl _ (h ▸ hi))
  rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_,Finset.prod_eq_zero (Finset.mem_univ i) ?_]
  all_goals simp [Matrix.charmatrix_apply_ne _ _ _ hn,he _ _ hi.le,hz _ _ hi]

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def limiting (G : Graded n g q) (σ a x : ℝ) := σ • G.D₀ x + G.upper a x

theorem limiting_cp (h : G.Shape x) (σ a : ℝ) :
    cp (G.limiting σ a x) = cp (σ • G.D₀ x) := by
  apply cp_triangular G.level
  · intro i j hij
    rw [limiting,mat_add]
    simp [upper,not_lt.mpr hij]
  intro i j hij
  rw [mat_smul,Matrix.smul_apply,(h.2 i j).1 hij.ne',smul_zero]

theorem limiting_leader (h : G.Shape x) (a : ℝ) (hl : Leader (σ • G.D₀ x) r 0) :
    Leader (G.limiting σ a x) r 0 := by
  unfold Leader
  rw [limiting_cp h]
  exact hl


theorem coord_mat (A : Op g) (i j : Fin g) : coordinate i (A (axis j)) = mat A i j :=
  (mat_entry A i j).symm

theorem Short.low (hs : G.Short k a b) : G.level G.lo = 0 := hs.1.2.2.2.2.2.1
theorem Short.high (hs : G.Short k a b) : G.level G.hi = k-1 := hs.1.2.2.2.2.2.2.1

theorem Short.limiting_left (hs : G.Short k a b) (hx : x ∈ Icc a b) (σ r : ℝ) :
    G.limiting σ r x (axis G.lo) = (σ * G.slope G.lo x) • axis G.lo := by
  ext i
  change coordinate i (G.limiting σ r x (axis G.lo)) =
    coordinate i ((σ * G.slope G.lo x) • axis G.lo)
  rw [coord_mat,limiting,mat_add,mat_smul,map_smul,coord_axis]
  by_cases hi : i = G.lo
  · subst i
    simp [upper,slope]
  have he := ((hs.shape hx).2 G.lo i).2.1 (Or.inl rfl) (Ne.symm hi)
  simp [hi,he.2,upper,hs.low]

theorem Short.limiting_right (hs : G.Short k a b) (hx : x ∈ Icc a b) (σ r : ℝ) :
    (coordinate G.hi).comp (G.limiting σ r x) = (σ * G.slope G.hi x) • coordinate G.hi := by
  have he (i) : coordinate G.hi (G.limiting σ r x (axis i)) =
      (σ * G.slope G.hi x) * coordinate G.hi (axis i) := by
    rw [coord_mat,limiting,mat_add,mat_smul,coord_axis]
    by_cases hi : G.hi = i
    · subst i
      simp [upper,slope]
    have hh := ((hs.shape hx).2 G.hi i).2.1 (Or.inr rfl) hi
    have hle : G.level i ≤ G.level G.hi := by rw [hs.high]; exact Nat.le_sub_one_of_lt (hs.level i)
    simp [hi,hh.1,upper,not_lt.mpr hle]
  apply ContinuousLinearMap.ext
  intro v
  rw [← sum_axis v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact congrArg (fun z : ℝ => v i • z) (he i)

end Graded
end ReturnLaws
