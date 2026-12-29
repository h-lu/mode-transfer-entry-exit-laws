module

public import Statement
public import Proofs.GradeMode
public import Proofs.VariableStable

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform estimates for the exact transverse and scalar forcing -/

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

structure Tail (G : Graded n g q) (k : ℕ) (a b R₀ M : ℝ) (S : Scale q) : Prop
    extends G.Exterior k a b R₀ M S where
  margin : G.Margin k a b M S
  conn : ∀ t ≠ 0, ‖G.conn t‖ ≤ M/|t|
  ready : S.η * (M+2*M*M) ≤ 1/4
  slow : S.η ≤ decay M

theorem Short.tail (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ R₀ : ℝ in atTop, ∀ᶠ S in G.scales k ζ L,
      G.Tail k a b R₀ M S := by
  filter_upwards [hs.exterior hr,G.conn_bound,block_cost n g] with M he hc hb
  filter_upwards [he] with R₀ hh
  have ht := tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)
  have hv := ht.mul_const (M+2*M*M)
  rw [zero_mul] at hv
  filter_upwards [hh,hs.margin hr hb,hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    ht.eventually (gt_mem_nhds (decay_pos hb.pos))] with S hE hm hu hv'
  exact ⟨hE,hm,hc,hu.le,hv'.le⟩

def slopeCost (M : ℝ) := M^2+M*(M+1)
def forceCost (M : ℝ) := M+1+slopeCost M+M^3

theorem slopeCost_pos (hm : 0 < M) : 0 < slopeCost M := by unfold slopeCost; positivity
theorem forceCost_large (hm : 0 < M) : 1 ≤ forceCost M := by
  unfold forceCost
  linarith only [hm,slopeCost_pos hm,pow_pos hm 3]

namespace Tail
variable (hT : G.Tail k a b R₀ M S)
include hT

theorem eps_recip (ht : G.There a b R₀ S t) : S.e ≤ 1/|t| :=
  (le_div_iff₀ (abs_pos.mpr (hT.ne ht))).mpr (hT.err.dist _ ht.2)

theorem noise (ht : G.There a b R₀ S t) (y : Vec n) :
    ‖G.topNoise k S t y‖ ≤ S.η / |t|^2 * gauge g y ∧
    ‖G.botNoise k S t y‖ ≤ S.α^(k-1) * (1/|t|) * gauge g y := by
  have he := hT.phys.tiny.eps
  have ha := hT.phys.tiny.pos
  have ht' := hT.eps_recip ht
  have hn := gauge_nonneg g y
  refine ⟨(hT.err.high ht.2 (hT.dilation ht) y).trans ?_,
    (hT.margin.low hT.err ht.2 (hT.dilation ht) y).trans ?_⟩
  · have hh := mul_le_mul hT.phys.tiny.e_eta (pow_le_pow_left₀ he.le ht' 2)
      (sq_nonneg _) hT.phys.tiny.eta_pos.le
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,← pow_succ'] at hh
    exact mul_le_mul_of_nonneg_right hh hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one he.le hT.phys.tiny.e_one (by decide : (3:ℕ) ≠ 0)).trans ht')
      (by positivity)) hn

theorem top_force (ht : G.There a b R₀ S t) (y : Vec n) :
    ‖G.topForce k S t y‖ ≤ (M+1)/|t| * gauge g y := by
  have hp := hT.pos
  have he := hT.err.tiny.eps
  have hu : ‖G.topNoise k S t y‖ ≤ 1/|t| * gauge g y :=
    (hT.err.high ht.2 (hT.dilation ht) y).trans (mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one he.le hT.phys.tiny.e_one (by decide : (3:ℕ) ≠ 0)).trans
        (hT.eps_recip ht)) (gauge_nonneg _ _))
  rw [topForce,add_apply,ContinuousLinearMap.comp_apply,add_div,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (((G.conn t).le_of_opNorm_le
    (hT.conn t (hT.ne ht)) _).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (by positivity))) hu)

theorem modal_bound (ht : G.There a b R₀ S t) (y : Vec n) :
    |G.modal k S t y| ≤ M * gauge g y := by
  rw [modal_eq,← Real.norm_eq_abs]
  exact ((G.pRow k S t).le_of_opNorm_le (hT.row ht) _).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hT.pos.le)

theorem transverse_bound (ht : G.There a b R₀ S t) (y : Vec n) :
    ‖G.transverse k S t y‖ ≤ (1+M)*gauge g y := by
  rw [transverse_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,pCol,hT.column ht,mul_one,add_mul,one_mul]
  exact add_le_add (le_max_left _ _) (hT.modal_bound ht y)

theorem speeds (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) :
    ‖deriv (G.pCol k S) t‖ ≤ M^2/|t| ∧ ‖deriv (G.pRow k S) t‖ ≤ M^2/|t| := by
  have h := mul_le_mul_of_nonneg_left (hT.speed (hw.loc _ ht)) hT.pos.le
  rw [← mul_div_assoc,← sq] at h
  exact ⟨(hT.pair_speed hw ht).1.trans h,(hT.pair_speed hw ht).2.trans h⟩

theorem modal_slope (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) (y : Vec n) :
    |G.modalSlope k S t y| ≤ slopeCost M/|t| * gauge g y := by
  have hp := hT.pos
  have hl := hw.loc _ ht
  rw [← Real.norm_eq_abs,modalSlope,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  refine (norm_add_le _ _).trans ?_
  have h₁ := ((deriv (G.pRow k S) t).le_of_opNorm_le (hT.speeds hw ht).2 (fstC g n y)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ ‖sndC g n y‖) (by positivity))
  have h₂ := ((G.pRow k S t).le_of_opNorm_le (hT.row hl) _).trans
    (mul_le_mul_of_nonneg_left (hT.top_force hl y) hp.le)
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold gauge slopeCost
  ring

theorem trans_force (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) (y : Vec n) :
    ‖G.transverseForce k S t y‖ ≤ forceCost M/|t| * gauge g y := by
  have hp := hT.pos
  have hl := hw.loc _ ht
  rw [transverseForce,sub_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (hT.top_force hl y)
    (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,pCol,hT.column hl,mul_one]
  refine (add_le_add le_rfl (add_le_add (hT.modal_slope hw ht y) (mul_le_mul
    (hT.modal_bound hl y) (hT.speeds hw ht).1 (norm_nonneg _)
      (mul_nonneg hp.le (gauge_nonneg _ _))))).trans_eq ?_
  unfold forceCost
  ring

theorem bot_force (ht : G.There a b R₀ S t) (y : Vec n) :
    ‖G.botNoise k S t y‖ ≤ forceCost M/|t| * gauge g y := by
  have h := (pow_le_one₀ hT.phys.tiny.pos.le hT.phys.tiny.alpha (n := k-1)).trans
    (forceCost_large hT.pos)
  refine (hT.noise ht y).2.trans (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg _ _))
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

theorem residual (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) (y : Vec n) :
    |G.modalSlope k S t y - G.drift k S t * G.modal k S t y| ≤
      2*M^2/|t| * ‖G.transverse k S t y‖ + M * (S.η / |t|^2 * gauge g y) := by
  have hp := hT.pos
  have hl := hw.loc _ ht
  rw [hT.modal_residual hw ht,← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
    (((G.pRow k S t).le_of_opNorm_le (hT.row hl) _).trans
      (mul_le_mul_of_nonneg_left (hT.noise hl y).1 hp.le)))
  have hh := (G.pRow k S t).le_of_opNorm_le (hT.row hl)
    (G.conn t (G.transverse k S t y))
  refine (add_le_add ((deriv (G.pRow k S) t).le_of_opNorm_le (hT.speeds hw ht).2 _)
    (hh.trans (mul_le_mul_of_nonneg_left
      ((G.conn t).le_of_opNorm_le (hT.conn t (hT.ne hl)) _) hp.le))).trans_eq ?_
  ring

end Tail
end Graded
end ReturnLaws
