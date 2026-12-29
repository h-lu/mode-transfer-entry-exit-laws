module

public import Statement
public import Proofs.GradeCompression
public import Proofs.LeaderAffine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The nonsingular endpoint chart and its relation to the tail dilation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
variable {π₀ π₁ : Args q}

def endScale (G : Graded n g q) (x : ℝ) := G.outerD (x-G.c)

def endModel (G : Graded n g q) (k : ℕ) (p : Args q) :=
  let D := G.endScale p.2.2
  (1/|p.2.2-G.c|) • (D.inverse * (G.reduced (gradeOrder k) p - G.lc • 1) * D)

def endPair (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  choose (G.orient σ) (G.endModel k p)

theorem end_valid (G : Graded n g q) (hx : x ≠ G.c) :
    InversePair (G.endScale x) (G.endScale x).inverse :=
  G.outer_valid (sub_ne_zero.mpr hx)

theorem end_left (G : Graded n g q) (hx : x < G.c) (z : Vec g) :
    G.endScale x z G.lo = z G.lo := by
  change diagOp (fun i => |x-G.c| ^ G.power (x-G.c) i) z G.lo = _
  rw [diag_apply,power,ite_eq_left (sub_neg.mpr hx),sub_self,zpow_zero,one_mul]

theorem end_right (G : Graded n g q) (hx : G.c < x) :
    (G.endScale x).inverse (axis G.hi) = axis G.hi := by
  have he : G.endScale x (axis G.hi) = axis G.hi := by
    ext i
    change diagOp (fun i => |x-G.c| ^ G.power (x-G.c) i) (axis G.hi) i = _
    rw [diag_apply]
    by_cases hi : i = G.hi
    · rw [hi,power,ite_eq_right (not_lt.mpr (sub_nonneg.mpr hx.le)),sub_self,zpow_zero,one_mul]
    simp [axis,hi]
  simpa only [he] using (G.end_valid hx.ne').back (axis G.hi)

theorem time_neg (ha : 0 < S.α) (hx : x < G.c) : S.t G.c x < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hx) ha

theorem time_pos (ha : 0 < S.α) (hx : G.c < x) : 0 < S.t G.c x := by
  exact div_pos (sub_pos.mpr hx) ha

theorem time_ne (ha : 0 < S.α) (hx : x ≠ G.c) : S.t G.c x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hx) ha.ne'

theorem time_sign (ha : 0 < S.α) (hx : x ≠ G.c) : sgn (S.t G.c x) = sgn (x-G.c) := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [sgn,sgn,Real.sign_of_neg (time_neg ha h),Real.sign_of_neg (sub_neg.mpr h)]
  rw [sgn,sgn,Real.sign_of_pos (time_pos ha h),Real.sign_of_pos (sub_pos.mpr h)]

theorem end_h (G : Graded n g q) (k : ℕ) (e : ℝ) (ha : 0 < S.α) (hx : x ≠ G.c) :
    G.H k S e (S.t G.c x) = G.endModel k (S.ξ,e,x) := by
  apply mat_injective
  ext i j
  rw [H,G.outer_entry (time_ne ha hx),F,G.weighted_entry ha,x_t ha]
  change _ = mat ((1/|x-G.c|) • ((G.outerD (x-G.c)).inverse *
    (G.star (gradeOrder k) S.ξ e x - G.lc • 1) * G.outerD (x-G.c))) i j
  rw [G.outer_entry (sub_ne_zero.mpr hx),← mul_assoc]
  have he : |x-G.c| = |S.t G.c x| * S.α := by
    rw [Scale.t,abs_div,abs_of_pos ha,div_mul_cancel₀ _ ha.ne']
  rw [he,entryScale,entryScale,entryScale,mul_pow,mul_pow,div_mul_div_comm]

theorem end_tail (G : Graded n g q) (ha : 0 < S.α) (hx : x ≠ G.c) :
    G.tailD S x = S.α ^ G.level (if x < G.c then G.lo else G.hi) • G.endScale x := by
  let j := if x < G.c then G.lo else G.hi
  have ht := time_ne ha hx
  have hn := sub_ne_zero.mpr hx
  have hh : (S.t G.c x < 0) ↔ x < G.c := by rw [Scale.t,div_lt_iff₀ ha,zero_mul,sub_neg]
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change diagOp (fun m => S.α^G.level m)
    (diagOp (fun m => |S.t G.c x|^G.power (S.t G.c x) m) z) i =
      (S.α^G.level j • diagOp (fun m => |x-G.c|^G.power (x-G.c) m) z : Vec g) i
  rw [diag_apply,diag_apply,PiLp.smul_apply,diag_apply,smul_eq_mul,power,power]
  simp only [hh,sub_neg]
  rw [
    zpow_sub₀ (abs_ne_zero.mpr ht),zpow_sub₀ (abs_ne_zero.mpr hn),zpow_natCast,
    zpow_natCast,zpow_natCast,zpow_natCast,Scale.t,abs_div,abs_of_pos ha,div_pow,div_pow]
  dsimp [j]
  field_simp

theorem Short.left_tail (hs : G.Short k a b) (ha : 0 < S.α) (hx : x < G.c) :
    G.tailD S x = G.endScale x := by
  rw [end_tail _ ha hx.ne,ite_eq_left hx,hs.low,pow_zero,one_smul]

theorem Short.right_tail (hs : G.Short k a b) (ha : 0 < S.α) (hx : G.c < x) :
    G.tailD S x = S.α^(k-1) • G.endScale x := by
  rw [end_tail _ ha hx.ne',ite_eq_right hx.not_gt,hs.high]

theorem Short.end_limit (hs : G.Short k a b) (hx : x ∈ Icc a b) (hn : x ≠ G.c) :
    G.endModel k (0,0,x) = G.limiting (sgn (x-G.c)) |x-G.c| x := by
  have hh := sub_ne_zero.mpr hn
  have hp := abs_pos.mpr hh
  apply mat_injective
  ext i j
  change mat ((1/|x-G.c|) • ((G.outerD (x-G.c)).inverse *
    (G.star (gradeOrder k) 0 0 x - G.lc • 1) * G.outerD (x-G.c))) i j = _
  rw [G.outer_entry hh,star_zero,(hs.shape hx).1,add_assoc,add_sub_cancel_left,
    mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,mul_add,
    (hs.shape hx).scale_upper,limiting,mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,
    smul_eq_mul]
  have he := (hs.shape hx).scale_diag hp i j (sgn (x-G.c))
  rw [mul_comm |x-G.c|,sgn_mul_abs] at he
  rw [he]

theorem Short.end_good (hs : G.Short k a b) (hx : x ∈ Icc a b) (hn : x ≠ G.c) :
    Good (G.orient (sgn (x-G.c))) (G.endModel k (0,0,x)) 0 := by
  rw [hs.end_limit hx hn,orient]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [sgn,Real.sign_of_neg (sub_neg.mpr h),ite_eq_left (by norm_num : (-1:ℝ)<0)]
    exact (hs.left hx _).1
  rw [sgn,Real.sign_of_pos (sub_pos.mpr h),ite_eq_right (by norm_num : ¬ (1:ℝ)<0)]
  exact (hs.right hx _).1

end Graded
end ReturnLaws
