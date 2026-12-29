module

public import Statement
public import Proofs.ChainPencil

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A uniform majorant for the scaled matrix on each tail -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}
theorem Short.excess_le (hs : G.Short k a b) (i p : Fin g) :
    G.excess i p + 2 - G.count i p ≤ k + 2 := by
  have := hs.level p
  unfold excess
  omega

theorem low_degree (G : Graded n g 0) (he : 2*m < k) (hl : 1 ≤ l)
    (h : G.count i p ≤ 2) :
    G.degree k m l i p = m * (G.excess i p + 2 - G.count i p) + (l*k-2*m) := by
  have h₁ := Nat.mul_le_mul_left m h
  have h₂ := Nat.le_mul_of_pos_left k (show 0 < l from hl)
  rw [degree,Nat.mul_sub,Nat.mul_add]
  omega

theorem low_term (G : Graded n g 0) (he : 2*m < k) (hl : 1 ≤ l)
    (h : G.count i p ≤ 2) (hw : 0 < w) (r : ℝ) :
    G.entryScale w i p * r ^ G.degree k m l i p =
      (r^m*w) ^ (G.excess i p + 2 - G.count i p) * r ^ (l*k-2*m) / w^2 := by
  rw [entryScale,G.low_degree he hl h,pow_add,pow_mul,mul_pow,
    pow_sub₀ _ hw.ne' (show G.count i p ≤ G.excess i p + 2 by omega),pow_add]
  field_simp

def major (r w : ℝ) := 1/w^3 + r/w^2

theorem major_pos (hr : 0 ≤ r) (hw : 0 < w) : 0 < major r w := by
  unfold major
  positivity

theorem Short.scale_bound (hs : G.Short k a b) (he : 2*m < k) (hl : 1 ≤ l)
    (hr : r ∈ Icc (0:ℝ) 1) (hw : 1 ≤ w) (hd : 1 ≤ D) (hb : r^m*w ≤ D) (i p : Fin g) :
    G.entryScale w i p * r ^ G.degree k m l i p ≤ D^(k+2)*major r w := by
  have hw' := zero_lt_one.trans_le hw
  have hr' := hr.1
  have hd' := zero_lt_one.trans_le hd
  by_cases h : G.count i p ≤ 2
  · rw [G.low_term he hl h hw']
    have hh : (r^m*w) ^ (G.excess i p + 2 - G.count i p) ≤ D^(k+2) :=
      (pow_le_pow_left₀ (by positivity) hb _).trans
        (pow_le_pow_right₀ hd (hs.excess_le i p))
    have hh' : r^(l*k-2*m) ≤ r :=
      pow_le_of_le_one hr' hr.2 (by have := Nat.le_mul_of_pos_left k (show 0 < l from hl); omega)
    have hu : r/w^2 ≤ major r w := le_add_of_nonneg_left (by positivity)
    rw [mul_div_assoc]
    exact mul_le_mul hh ((div_le_div_of_nonneg_right hh' (sq_nonneg w)).trans hu) (by positivity)
      (by positivity)
  rw [G.entryScale_lower _ _ _ (by omega)]
  have ht : r ^ G.degree k m l i p ≤ 1 := pow_le_one₀ hr' hr.2
  have hx : 1/w^(G.count i p) ≤ 1/w^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hw (by omega))
  have hu : 1/w^3 ≤ major r w := le_add_of_nonneg_right (by positivity)
  exact ((mul_le_of_le_one_right (by positivity) ht).trans (hx.trans hu)).trans
    (le_mul_of_one_le_left (major_pos hr' hw').le (one_le_pow₀ hd))

theorem Short.jet_bound (hs : G.Short k a b) (J : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ i p, ∀ j < J, ∀ x ∈ Icc a b, |G.jetVal J (j+1) i p x| ≤ C := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun p =>
    (eventually_all_finite (finite_Iio J)).mpr (fun j _ => ?_)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G.jetVal J (j+1) i p)
    (s := Icc a b) (fun x hx => (hs.jetVal_smooth hx _ _ i p).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop M] with C hC x hx
  exact (Real.norm_eq_abs _).symm.le.trans ((hM x hx).trans hC)


def tilted (G : Graded n g 0) (k m J : ℕ) (r t : ℝ) :=
  (1/|t|) • ((G.outerD t).inverse * G.innerModel k m J r t * G.outerD t)

theorem tilted_absc (G : Graded n g 0) (k m J : ℕ) (r : ℝ) (ht : t ≠ 0) :
    absc (G.tilted k m J r t) = absc (G.innerModel k m J r t) / |t| := by
  rw [tilted,absc_scale G.dim_pos _ (one_div_pos.mpr (abs_pos.mpr ht)),
    (G.outer_valid ht).absc,one_div,inv_mul_eq_div]

theorem tilted_entry (ht : t ≠ 0) (hs : G.Shape (G.c + r^m*t)) (k J : ℕ) (i p : Fin g) :
    mat (G.tilted k m J r t - G.limiting (sgn t) (r^m*|t|) (G.c + r^m*t)) i p =
      G.entryScale |t| i p * G.loading k m J r (G.c + r^m*t) i p := by
  rw [mat_sub,Matrix.sub_apply,tilted,G.outer_entry ht]
  have hh := hs.scale_diag (abs_pos.mpr ht) i p (sgn t)
  rw [mul_comm |t|,sgn_mul_abs] at hh
  simp only [innerModel,moving,limiting,mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,
    smul_eq_mul,mul_add,hh,scale_upper,mat_op,Matrix.of_apply]
  ring

theorem Short.tilted_error (hs : G.Short k a b) (he : 2*m < k) (J : ℕ)
    (hd : 1 ≤ D) :
    ∃ M > 0, ∀ r ∈ Icc (0:ℝ) 1, ∀ t, 1 ≤ |t| → r^m*|t| ≤ D → G.c+r^m*t ∈ Icc a b →
      ‖G.tilted k m J r t - G.limiting (sgn t) (r^m*|t|) (G.c+r^m*t)‖ ≤ M*major r |t| := by
  obtain ⟨C,hC,hj⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.jet_bound J)).exists
  have hd' := zero_lt_one.trans_le hd
  let M := ‖array g‖ * (J*(D^(k+2)*C))
  refine ⟨M+1,by unfold M; positivity,fun r hr t ht ht' hx => ?_⟩
  have hw := zero_lt_one.trans_le ht
  have hr' := hr.1
  have hm := major_pos hr' hw
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le)
  dsimp only [M]
  rw [mul_assoc ‖array g‖,mul_assoc (J:ℝ)]
  apply norm_of_entries (by positivity)
  intro i p
  rw [tilted_entry (abs_pos.mp hw) (hs.shape hx),loading,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (D^(k+2)*C*major r |t|) ?_).trans_eq ?_
  · intro j hh
    have hu := hs.scale_bound he (Nat.succ_pos j) hr ht hd ht' i p
    have hl : 0 ≤ G.entryScale |t| i p := by unfold entryScale; positivity
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hl (pow_nonneg hr' _))]
    exact (mul_le_mul hu (hj i p j (Finset.mem_range.mp hh) _ hx) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  simp [nsmul_eq_mul]

end Graded
end ReturnLaws
