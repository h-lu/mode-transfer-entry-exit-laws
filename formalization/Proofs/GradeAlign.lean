module

public import Statement
public import Proofs.GradePropagation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Removing a moving multiple of the exact reference solution -/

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
open Lyapunov

def ratio (G : Graded n g q) (k : ℕ) (S : Scale q) (u : ℝ) (Z : ℝ → Vec n) (t : ℝ) :=
  G.modal k S t (Z t) / G.modal k S t (G.reference k S u t)

def reject (G : Graded n g q) (k : ℕ) (S : Scale q) (u : ℝ) (Z : ℝ → Vec n) (t : ℝ) :=
  Z t - G.ratio k S u Z t • G.reference k S u t

def ratioSlope (G : Graded n g q) (k : ℕ) (S : Scale q) (u : ℝ) (Z : ℝ → Vec n) (t : ℝ) :=
  G.modalSlope k S t (G.reject k S u Z t) / G.modal k S t (G.reference k S u t)

namespace RegularTail
variable (hT : G.RegularTail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem reject_null (ht : t ∈ Icc u v) (Z : ℝ → Vec n) :
    G.modal k S t (G.reject k S u Z t) = 0 := by
  rw [reject,map_sub,map_smul,smul_eq_mul,ratio,div_mul_cancel₀ _ (hT.ref_pos hw ht).ne',
    sub_self]

theorem ratio_deriv (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    HasDerivWithinAt (G.ratio k S u Z) (G.ratioSlope k S u Z t) (Icc u v) t := by
  have hh := hT.ref_pos hw ht
  have hd := (hT.modal_deriv hw hZ ht).fun_div (hT.modal_deriv hw (hT.ref_travels hw) ht) hh.ne'
  apply hd.congr_deriv
  rw [ratioSlope,reject,map_sub,map_smul,smul_eq_mul,ratio]
  field_simp

theorem ratio_slope (ht : t ∈ Icc u v) (Z : ℝ → Vec n) :
    |G.ratioSlope k S u Z t| ≤ angleCost M * gauge g (G.reject k S u Z t) := by
  have hu := hT.ref_pos hw ht
  have hp := hT.pos
  have hq := transBound_pos M
  have h₁ := div_le_self (slopeCost_pos hp).le (hT.radius (hw.loc _ ht))
  have h₂ := (hT.modal_slope hw ht (G.reject k S u Z t)).trans
    (mul_le_mul_of_nonneg_right h₁ (gauge_nonneg _ _))
  rw [ratioSlope,abs_div,abs_of_pos hu]
  refine (div_le_div₀ (mul_nonneg (slopeCost_pos hp).le (gauge_nonneg _ _))
    h₂ (by positivity) (hT.ref_lower hw ht)).trans_eq ?_
  unfold angleCost
  rw [one_div,div_inv_eq_mul]
  ring

theorem reject_start (Z : ℝ → Vec n) :
    gauge g (G.reject k S u Z u) ≤ (1+M) * gauge g (Z u) := by
  have hl := hw.loc _ (left_mem_Icc.mpr hw.span.le)
  rw [reject,ratio,hT.ref_initial hw,hT.modal_col hl,div_one,split_gauge _ _ _ _ _ hT.dim]
  exact max_le (hT.transverse_bound hl _) ((le_max_right _ _).trans
    (le_mul_of_one_le_left (gauge_nonneg _ _) (le_add_of_nonneg_right hT.pos.le)))

theorem reject_top (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    HasDerivWithinAt (high g (G.reject k S u Z))
      (G.topRhs k S t (G.reject k S u Z t) -
        G.ratioSlope k S u Z t • fstC g n (G.reference k S u t)) (Icc u v) t := by
  have hd := (hZ.top t ht).fun_sub ((hT.ratio_deriv hw hZ ht).fun_smul
    ((hT.ref_travels hw).top t ht))
  unfold high
  simp only [reject,map_sub,map_smul]
  apply hd.congr_deriv
  simp only [high]
  abel

theorem reject_bot (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    HasDerivWithinAt (low g (G.reject k S u Z))
      (G.botRhs k S σ t (G.reject k S u Z t) -
        G.ratioSlope k S u Z t • sndC g n (G.reference k S u t)) (Icc u v) t := by
  have hd := (hZ.bot t ht).fun_sub ((hT.ratio_deriv hw hZ ht).fun_smul
    ((hT.ref_travels hw).bot t ht))
  unfold low
  simp only [reject,map_sub,map_smul]
  apply hd.congr_deriv
  simp only [low]
  abel

theorem reject_force {l : ℕ} {z w : Vec l} (ht : t ∈ Icc u v) (Z : ℝ → Vec n)
    (hz : ‖z‖ ≤ (M+1+forceCost M) * gauge g (G.reject k S u Z t)) (hw' : ‖w‖ ≤ steady M) :
    ‖z-G.ratioSlope k S u Z t • w‖ ≤ compressCost M * gauge g (G.reject k S u Z t) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add hz (mul_le_mul (hT.ratio_slope hw ht Z) hw' (norm_nonneg _)
    (mul_nonneg (angleCost_pos hT.pos).le (gauge_nonneg _ _)))).trans_eq ?_
  unfold compressCost
  ring

theorem reject_upper (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    ∃ z, HasDerivWithinAt (high g (G.reject k S u Z))
      ((|t|/S.η) • G.topOp k S σ t (high g (G.reject k S u Z) t) + z) (Icc u v) t ∧
      ‖z‖ ≤ compressCost M * gauge g (G.reject k S u Z t) := by
  have hl := hw.loc _ ht
  have hd := hT.reject_top hw hZ ht
  have hc := hT.top_transverse hl (hw.side _ ht) (G.reject k S u Z t)
  rw [transverse_eq,hT.reject_null hw ht,zero_smul,sub_zero] at hc
  rw [topRhs,add_apply,smul_apply,ContinuousLinearMap.comp_apply,← hc,add_sub_assoc] at hd
  refine ⟨_,hd,hT.reject_force hw ht Z ?_ ((le_max_left _ _).trans (hT.ref_gauge hw ht))⟩
  have hp := hT.pos
  exact (hT.top_force hl _).trans (mul_le_mul_of_nonneg_right
    ((div_le_self (by positivity) (hT.radius hl)).trans (le_add_of_nonneg_right
      (zero_le_one.trans (forceCost_large hp)))) (gauge_nonneg _ _))

theorem reject_lower (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    ∃ z, HasDerivWithinAt (low g (G.reject k S u Z))
      ((1/(S.η*S.α)) • G.bottomOp k S σ t (low g (G.reject k S u Z) t) + z) (Icc u v) t ∧
      ‖z‖ ≤ compressCost M * gauge g (G.reject k S u Z t) := by
  have hl := hw.loc _ ht
  have hd := hT.reject_bot hw hZ ht
  rw [botRhs,add_apply,smul_apply,ContinuousLinearMap.comp_apply,add_sub_assoc] at hd
  refine ⟨_,hd,hT.reject_force hw ht Z ?_ ((le_max_right _ _).trans (hT.ref_gauge hw ht))⟩
  have hp := hT.pos
  exact (hT.bot_force hl _).trans (mul_le_mul_of_nonneg_right
    ((div_le_self (zero_le_one.trans (forceCost_large hp)) (hT.radius hl)).trans
      (le_add_of_nonneg_left (by positivity))) (gauge_nonneg _ _))

theorem reject_cont (hZ : G.Travels k S σ u v Z) :
    ContinuousOn (fun t => gauge g (G.reject k S u Z t)) (Icc u v) := by
  have ht : ContinuousOn (high g (G.reject k S u Z)) (Icc u v) :=
    fun t h => (hT.reject_top hw hZ h).continuousWithinAt
  have hb : ContinuousOn (low g (G.reject k S u Z)) (Icc u v) :=
    fun t h => (hT.reject_bot hw hZ h).continuousWithinAt
  exact ht.norm.sup hb.norm

end RegularTail
end Graded
end ReturnLaws
