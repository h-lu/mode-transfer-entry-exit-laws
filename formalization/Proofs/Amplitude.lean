module

public import Statement
public import Proofs.Meetings

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact alternating positive excursions

Indexing by the output coordinate makes every recursive step remove the last
jump. Both coordinates can serve as the terminal observation. -/

namespace Excursion
variable {g : ℝ → ℝ} {a b e s t u : ℝ}

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl
@[simp] theorem other_one : other 1 = 0 := rfl
@[simp] theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl

def origin : ℕ → Fin 2 → Fin 2
  | 0, i => i
  | p+1, i => origin p (other i)

def weight (g : ℝ → ℝ) (e : ℝ) (i : Fin 2) (t s : ℝ) :=
  if i = 0 then (1 : ℝ) else discount g e t s

@[simp] theorem weight_zero (g : ℝ → ℝ) (e t s : ℝ) : weight g e 0 t s = 1 := rfl
@[simp] theorem weight_one (g : ℝ → ℝ) (e t s : ℝ) :
    weight g e 1 t s = discount g e t s := rfl

def amp (g : ℝ → ℝ) (e s : ℝ) : ℕ → Fin 2 → ℝ → ℝ
  | 0, j, t => weight g e j t s
  | p+1, j, t => ∫ x in s..t, weight g e j t x * amp g e s p (other j) x

@[simp] theorem amp_zero (g : ℝ → ℝ) (e s t : ℝ) : amp g e s 0 0 t = 1 := rfl
@[simp] theorem amp_one (g : ℝ → ℝ) (e s t : ℝ) : amp g e s 0 1 t = discount g e t s := rfl

theorem finish_zero (g : ℝ → ℝ) (e s t : ℝ) (p : ℕ) :
    amp g e s (p+1) 0 t = ∫ x in s..t, amp g e s p 1 x := by
  rw [amp]
  simp only [weight_zero,one_mul,other_zero]

theorem finish_one (g : ℝ → ℝ) (e s t : ℝ) (p : ℕ) :
    amp g e s (p+1) 1 t = ∫ x in s..t, discount g e t x * amp g e s p 0 x := rfl

theorem weight_pos (g : ℝ → ℝ) (e : ℝ) (i : Fin 2) (t s : ℝ) :
    0 < weight g e i t s := by
  unfold weight
  split
  · exact one_pos
  · exact discount_pos _ _ _ _

theorem amp_nonneg (g : ℝ → ℝ) (e : ℝ) (hst : s ≤ t) (p : ℕ) (i : Fin 2) :
    0 ≤ amp g e s p i t := by
  induction p generalizing i t with
  | zero => exact (weight_pos _ _ _ _ _).le
  | succ p ih =>
    rw [amp]
    exact intervalIntegral.integral_nonneg hst
      (fun _ hx => mul_nonneg (weight_pos _ _ _ _ _).le (ih hx.1 _))

theorem amp_cont (cg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (p : ℕ) (i : Fin 2) :
    ContinuousOn (amp g e s p i) (Icc a b) := by
  induction p generalizing i with
  | zero =>
    fin_cases i
    · exact continuousOn_const
    · exact discount_cont cg e hs
  | succ p ih =>
    fin_cases i
    · exact (prim_cont (ih 1) hs).congr (fun t _ => finish_zero g e s t p)
    have h := prim_cont ((discount_rev_cont cg e hs).mul (ih 0)) hs
    apply ((discount_cont cg e hs).mul h).congr
    intro t ht
    dsimp only [Pi.mul_apply]
    change amp g e s (p+1) 1 t = _
    rw [finish_one,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← mul_assoc,discount_chain cg e ht hs (uIcc_subset_Icc hs ht hx)]

theorem amp_mono (cg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (p : ℕ) : MonotoneOn (amp g e s p 0) (Icc s b) := by
  intro u hu t ht hut
  cases p with
  | zero => simp
  | succ p =>
    rw [finish_zero,finish_zero]
    exact integral_subinterval ((amp_cont cg e hs p 1).mono (Icc_subset_Icc hs.1 le_rfl))
      (fun _ hx => amp_nonneg g e hx.1 _ _) le_rfl le_rfl hu.1 hut ht.2

end Excursion
end ReturnLaws
