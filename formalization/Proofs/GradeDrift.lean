module

public import Statement
public import Proofs.GradeMetrics
public import Proofs.GradeConnection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrable projected connection on the outer intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}

def massRate (S : Scale q) (t : ℝ) := S.α + 1/|t|^2

def driftCost (M : ℝ) := M^4 + M^3 + M^2

theorem drift_regular (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :
    G.drift k S t =
      G.pRow k S t (G.conn t (G.pCol k S t) - deriv (G.pCol k S) t) := by
  rw [conn,smul_apply]
  rfl

theorem project_cost {p : Vec g} {l : Row g} {A : Op g}
    (hp : ‖p‖ ≤ u) (hl : ‖l‖ ≤ v) (ha : ‖A‖ ≤ x) :
    |l (A p)| ≤ v * (x*u) := by
  rw [← Real.norm_eq_abs]
  exact (l.le_opNorm _).trans (mul_le_mul hl ((A.le_opNorm _).trans
    (mul_le_mul ha hp (norm_nonneg _) ((norm_nonneg _).trans ha))) (norm_nonneg _)
    ((norm_nonneg _).trans hl))

namespace Exterior
variable (hE : G.Exterior k a b R₀ M S)
include hE

theorem seed_left (ht : G.There a b R₀ S t) (hl : t < 0) :
    (G.tailPair k (sgn t) (G.seed k S t)).1 = axis G.lo := by
  rw [tailPair,seed,sgn,Real.sign_of_neg hl,hE.short.tail_base ht.2,orient,
    ite_eq_left (by norm_num : (-1:ℝ) < 0)]
  exact (hE.short.left ht.2 _).2

theorem seed_right (ht : G.There a b R₀ S t) (hr : 0 < t) :
    ∃ c : ℝ, c > 0 ∧ (G.tailPair k (sgn t) (G.seed k S t)).2 = c • coordinate G.hi := by
  rw [tailPair,seed,sgn,Real.sign_of_pos hr,hE.short.tail_base ht.2,orient,
    ite_eq_right (by norm_num : ¬(1:ℝ) < 0)]
  exact (hE.short.right ht.2 _).2

theorem projected (ht : G.There a b R₀ S t) (hc : ‖G.conn t‖ ≤ M/|t|) :
    |G.pRow k S t (G.conn t (G.pCol k S t))| ≤ M * (M/|t| * (M*(M*S.α+1/|t|))) := by
  have hd := hE.distance ht
  rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub] at hd
  rcases lt_or_gt_of_ne (hE.ne ht) with hl|hr
  · rw [hE.seed_left ht hl] at hd
    have h := project_cost hd.1 (hE.row ht) hc
    rw [map_sub,G.conn_lo hl,sub_zero] at h
    exact h
  obtain ⟨c,_,he⟩ := hE.seed_right ht hr
  rw [he] at hd
  have hu : ‖(G.line k S t).r‖ ≤ M := (hE.column ht).le.trans hE.cost.large
  have h := project_cost hu hd.2 hc
  rw [sub_apply,smul_apply,G.conn_hi hr,smul_zero,sub_zero] at h
  refine h.trans_eq ?_
  ring

theorem drift_cont (hw : G.Wing a b R₀ S σ u v) :
    ContinuousOn (G.drift k S) (Icc u v) := by
  intro t ht
  have hl := hw.loc _ ht
  have hp := hE.col_smooth hl
  have hd := hp.derivWithin (m := 0) (by simp)
  simp_rw [show G.drift k S = fun t =>
    G.pRow k S t (G.conn t (G.pCol k S t)-deriv (G.pCol k S) t) from funext (G.drift_regular k S)]
  exact ((hE.row_smooth hl).continuousAt.clm_apply
    (((G.conn_smooth (hE.ne hl)).continuousAt.clm_apply hp.continuousAt).sub
      hd.continuousAt)).continuousWithinAt


theorem drift_bound (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v)
    (hc : ‖G.conn t‖ ≤ M/|t|) :
    |G.drift k S t| ≤ driftCost M * massRate S t := by
  have hl := hw.loc _ ht
  have hp := hE.pos
  have ha := hE.phys.tiny.pos
  have ht' := zero_lt_one.trans_le (hE.radius hl)
  have hr : 1/|t| ≤ 1 := (div_le_iff₀ ht').mpr (by simpa using hE.radius hl)
  have hs : pointSpeed S t ≤ massRate S t :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left ha.le)
  have hd := ((G.pRow k S t).le_opNorm (deriv (G.pCol k S) t)).trans
    (mul_le_mul (hE.row hl) ((hE.pair_speed hw ht).1.trans
      (mul_le_mul_of_nonneg_left hs hp.le)) (norm_nonneg _) hp.le)
  rw [drift_regular,map_sub]
  refine (abs_sub ..).trans ((add_le_add (hE.projected hl hc) hd).trans ?_)
  unfold driftCost massRate
  calc
    _ = M^4*S.α * (1/|t|) + M^3*(1/|t|^2) + M^2*(S.α+1/|t|^2) := by ring
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ M^4*S.α by positivity),
      show 0 ≤ M^3*S.α by positivity,show 0 ≤ M^4*(1/|t|^2) by positivity]

theorem mass_cont (hw : G.Wing a b R₀ S σ u v) :
    ContinuousOn (massRate S) (Icc u v) :=
  continuousOn_const.add (continuousOn_const.div (continuous_abs.continuousOn.pow 2)
    fun _ hx => pow_ne_zero 2 (abs_ne_zero.mpr (hE.ne (hw.loc _ hx))))

theorem mass_integral (hw : G.Wing a b R₀ S σ u v) {s t : ℝ}
    (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) (hst : s ≤ t) :
    (∫ x in s..t, massRate S x) ≤ M + 2 := by
  have hi : uIcc s t ⊆ Icc u v := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs.1 ht.2
  have hcont := ((hE.mass_cont hw).mono hi).intervalIntegrable (μ := volume)
  have hd (x) (hx : x ∈ uIcc s t) : HasDerivAt (fun y => S.α*y-y⁻¹) (massRate S x) x := by
    simpa [massRate,sq_abs,Pi.sub_def] using ((hasDerivAt_id' x).const_mul S.α).sub
      (hasDerivAt_inv (hE.ne (hw.loc _ (hi hx))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
  have hb (x) (hx : x ∈ Icc u v) : |x⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (hE.radius (hw.loc _ hx))
  have hu := (hw.loc _ hs).2.1
  have hv := (hw.loc _ ht).2.2
  unfold Scale.x at hu hv
  linarith only [hu,hv,hE.width,(abs_le.mp (hb _ hs)).2,(abs_le.mp (hb _ ht)).1]


theorem drift_abs (hw : G.Wing a b R₀ S σ u v) (hc : ∀ x ≠ 0, ‖G.conn x‖ ≤ M/|x|)
    (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) (hst : s ≤ t) :
    |∫ x in s..t, G.drift k S x| ≤ driftCost M * (M+2) := by
  have hi := Icc_subset_Icc hs.1 ht.2
  have hi' : uIcc s t ⊆ Icc u v := by rwa [uIcc_of_le hst]
  have hp := hE.pos
  have hd : 0 ≤ driftCost M := by unfold driftCost; positivity
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  refine (intervalIntegral.integral_mono_on hst
    (((hE.drift_cont hw).mono hi').norm.intervalIntegrable)
    (((hE.mass_cont hw).mono hi').const_mul (driftCost M) |>.intervalIntegrable) ?_).trans ?_
  · intro x hx
    rw [Real.norm_eq_abs]
    exact hE.drift_bound hw (hi hx) (hc x (hE.ne (hw.loc x (hi hx))))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hE.mass_integral hw hs ht hst) hd

end Exterior
end Graded
end ReturnLaws
