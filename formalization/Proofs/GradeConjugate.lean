module

public import Statement
public import Proofs.GradeModel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact level conjugation, including the negative and zero degree cases -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def entryScale (G : Graded n g q) (w : ℝ) (i j : Fin g) := w^G.excess i j / w^G.count i j

theorem entryScale_eq (G : Graded n g q) (hr : 0 < r) (i j : Fin g) :
    1/r * (r^G.level j / r^G.level i) = G.entryScale r i j := by
  unfold entryScale
  rw [div_mul_div_comm,one_mul,div_eq_div_iff (by positivity) (by positivity),
    ← pow_add,← pow_succ',← pow_add]
  congr 1
  unfold excess count
  omega

theorem entryScale_diag (G : Graded n g q) (hr : 0 < r) (i j : Fin g)
    (hij : G.level i = G.level j) : G.entryScale r i j = 1/r := by
  simp [← G.entryScale_eq hr,hij,hr.ne']

theorem entryScale_upper (G : Graded n g q) (r : ℝ) (i j : Fin g)
    (hij : G.level i < G.level j) : G.entryScale r i j = r^G.excess i j := by
  simp [entryScale,count,Nat.sub_eq_zero_of_le (show 1 + G.level i ≤ G.level j by omega)]

theorem entryScale_lower (G : Graded n g q) (r : ℝ) (i j : Fin g)
    (hij : 0 < G.count i j) : G.entryScale r i j = 1 / r^G.count i j := by
  have hz : G.excess i j = 0 := by unfold excess; unfold count at hij; omega
  rw [entryScale,hz,pow_zero]

theorem weighted_entry (G : Graded n g q) (hr : 0 < r) (A : Op g) (i j : Fin g) :
    mat ((1/r) • ((G.weights r).inverse * A * G.weights r)) i j =
      G.entryScale r i j * mat A i j := by
  have hd (i) : r^G.level i ≠ 0 := (pow_pos hr _).ne'
  rw [mat_smul,Matrix.smul_apply,smul_eq_mul,← G.entryScale_eq hr,mul_assoc (1/r)]
  exact congrArg ((1/r) * ·) (diag_entry hd A i j)

theorem outer_entry (G : Graded n g q) (ht : t ≠ 0) (A : Op g) (i j : Fin g) :
    mat ((1/|t|) • ((G.outerD t).inverse * A * G.outerD t)) i j =
      G.entryScale |t| i j * mat A i j := by
  have hr := abs_pos.mpr ht
  have hd (i) : |t|^G.power t i ≠ 0 := (zpow_pos hr _).ne'
  have he : |t|^G.power t j / |t|^G.power t i = |t|^G.level j / |t|^G.level i := by
    rw [← zpow_sub₀ hr.ne',power,power,sub_sub_sub_cancel_right,zpow_sub₀ hr.ne',
      zpow_natCast,zpow_natCast]
  rw [mat_smul,Matrix.smul_apply,smul_eq_mul,← G.entryScale_eq hr,mul_assoc (1/|t|),← he]
  exact congrArg ((1/|t|) * ·) (diag_entry hd A i j)


theorem Shape.scale_diag (h : G.Shape x) (hr : 0 < r) (i j : Fin g) (t : ℝ) :
    G.entryScale r i j * (r*t * mat (G.D₀ x) i j) = t * mat (G.D₀ x) i j := by
  by_cases he : G.level i = G.level j
  · rw [G.entryScale_diag hr _ _ he]
    field_simp
  rw [(h.2 _ _).1 he,mul_zero,mul_zero,mul_zero]

theorem Shape.scale_upper (h : G.Shape x) (r : ℝ) (i j : Fin g) :
    G.entryScale r i j * mat (G.U x) i j = mat (G.upper r x) i j := by
  by_cases he : G.level i < G.level j
  · rw [G.entryScale_upper _ _ _ he]
    simp only [upper,mat_op,Matrix.of_apply,ite_eq_left he,excess]
  simp [upper,he,(h.2 _ _).2.2 (le_of_not_gt he)]

theorem scale_upper (G : Graded n g q) (w r x : ℝ) (i j : Fin g) :
    G.entryScale r i j * mat (G.upper w x) i j = mat (G.upper (w*r) x) i j := by
  by_cases he : G.level i < G.level j
  · rw [G.entryScale_upper _ _ _ he]
    simp only [upper,mat_op,Matrix.of_apply,ite_eq_left he,excess,mul_pow]
    ring
  simp [upper,he]

theorem scale_residue (G : Graded n g q) (hr : 0 < r) (w t y : ℝ) (i j : Fin g) :
    G.entryScale r i j * (w^G.excess i j * (r*t)^G.count i j * y) =
      (w*r)^G.excess i j * t^G.count i j * y := by
  rw [entryScale,mul_pow,mul_pow]
  field_simp

theorem scale_packet (G : Graded n g q) (hr : 0 < r) (X : Coeff g k) (t : ℝ) (i j : Fin g) :
    G.entryScale r i j * G.packet X (r*t) i j =
      G.packet (G.attenuate r⁻¹ X) t i j := by
  rw [packet,Finset.mul_sum,packet]
  apply Finset.sum_congr rfl
  intro l hl
  have hu := Finset.mem_range.mp hl
  rw [G.entryScale_lower _ _ _ (lt_of_le_of_lt (Nat.zero_le l) hu)]
  by_cases hk : l < k
  · simp only [atNat,dite_eq_left hk,attenuate,ite_eq_left hu,inv_pow,mul_pow]
    rw [pow_sub₀ r hr.ne' hu.le]
    field_simp
  simp [atNat,hk]

end Graded
end ReturnLaws
