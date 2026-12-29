module

public import Statement
public import Proofs.GradeMiddle
public import Proofs.PerronSplit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform bound on the fixed lower semigroup in Construction 6.4 -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
open Perron

theorem project_semi {A : Op n} {B : Op m} {P : Vec n →L[ℝ] Vec m}
    (h : ∀ y, P (A y) = r • B (P y)) (ht : 0 ≤ t) (z : Vec n) :
    P (semi A t z) = semi B (r*t) (P z) := by
  have hl := left_mem_Icc.mpr ht
  refine Volterra.unique (B := fun _ => r • B) (Y := fun t => P (semi A t z))
    (W := fun t => semi B (r*t) (P z)) continuousOn_const hl (by simp) ?_ ?_
    (right_mem_Icc.mpr ht)
  · intro x _
    apply (P.hasFDerivAt.comp_hasDerivWithinAt x ((semi_deriv A x).clm_apply
      (hasDerivAt_const x z)).hasDerivWithinAt).congr_deriv
    rw [map_zero,add_zero,mul_apply_eq_comp,h,smul_apply]
  intro x _
  apply (((semi_deriv B (r*x)).scomp x ((hasDerivAt_id' x).const_mul r)).clm_apply
    (hasDerivAt_const x (P z))).hasDerivWithinAt.congr_deriv
  simp only [Function.comp_apply,map_zero,add_zero,mul_one,smul_apply,mul_apply_eq_comp]

theorem stable_parts (G : Graded n g q) (hg : g ≤ n) (S : Scale q) (z : Vec n) :
    fstC g n (G.stable S z) = 0 ∧
    sndC g n (G.stable S z) = (1/S.α) • G.coreStable (sndC g n z) := by
  rw [stable,complement,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_smul,map_smul]
  rw [fst_lower hg,snd_insert hg,smul_zero]
  simp only [coreStable,lowerBlock,ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,one_apply_eq_self,map_sub,map_smul]
  rw [show extractAt (n-g) n g (insertAt n (n-g) g (extractAt (n-g) n g z)) =
    extractAt (n-g) n g z from snd_insert hg _]
  exact ⟨trivial,rfl⟩

theorem kernel_eq (G : Graded n g q) (S : Scale q) (t s : ℝ) :
    G.kernel S t s = semi (G.stable S) ((t-s)/S.η) := rfl

@[simp] theorem kernel_self (G : Graded n g q) (S : Scale q) (t : ℝ) :
    G.kernel S t t = 1 := by rw [kernel_eq,sub_self,zero_div,semi_zero]

theorem kernel_chain (G : Graded n g q) (S : Scale q) (t u s : ℝ) :
    G.kernel S t u * G.kernel S u s = G.kernel S t s := by
  simp only [kernel_eq,← semi_add,← add_div]
  rw [sub_add_sub_cancel]


theorem kernel_column (G : Graded n g q) (hg : g ≤ n) (he : 0 < S.η)
    (hst : s ≤ t) (z : Vec n) :
    fstC g n (G.kernel S t s z) = fstC g n z ∧
    sndC g n (G.kernel S t s z) =
      semi G.coreStable (1/S.α * ((t-s)/S.η)) (sndC g n z) := by
  have hh := div_nonneg (sub_nonneg.mpr hst) he.le
  rw [kernel_eq]
  refine ⟨?_,project_semi (fun y => (G.stable_parts hg S y).2) hh z⟩
  have h (y) : fstC g n (G.stable S y) = (0:ℝ) • (0:Op g) (fstC g n y) := by
    rw [(G.stable_parts hg S y).1,zero_smul]
  rw [project_semi h hh,zero_mul,semi_zero,one_apply_eq_self]

theorem Short.kernel_bound (hs : G.Short k a b) :
    ∀ᶠ C : ℝ in atTop, ∀ S : Scale q, Tiny S → ∀ t s : ℝ, s ≤ t → ‖G.kernel S t s‖ ≤ C := by
  obtain ⟨K,hK,σ,hσ,hk⟩ := stable_decay hs.core_stable
  obtain ⟨P,hP⟩ := (block_cost n g).exists
  have hp := hP.pos
  have hl := zero_lt_one.trans_le hK
  filter_upwards [eventually_ge_atTop (P*K*P)] with C hc S hS t s hst
  have ha := hS.pos
  have he := hS.eta_pos
  let τ := 1/S.α * ((t-s)/S.η)
  have ht : 0 ≤ τ := mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hst) he.le)
  have hm := (hk τ ht).trans (mul_le_of_le_one_right hl.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht)))
  refine ContinuousLinearMap.opNorm_le_bound _ ((by positivity : 0 ≤ P*K*P).trans hc) fun z => ?_
  have hh : gauge g (G.kernel S t s z) ≤ K * gauge g z := by
    obtain ⟨h₁,h₂⟩ := G.kernel_column hs.subdim he hst z
    rw [gauge,h₁,h₂]
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (gauge_nonneg g _) hK))
      (((semi G.coreStable τ).le_opNorm _).trans
        (mul_le_mul hm (le_max_right _ _) (norm_nonneg _) hl.le))
  refine (hP.norm_le _).trans ?_
  calc
    _ ≤ P * (K * (P*‖z‖)) := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (hP.gauge_le _) hl.le)) hp.le
    _ = P*K*P * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)

theorem kernel_cont (G : Graded n g q) (S : Scale q) (t : ℝ) : Continuous (G.kernel S t) :=
  (semi_cont (G.stable S)).comp (show Continuous (fun s => (t-s)/S.η) by fun_prop)

theorem kernel_fwd (G : Graded n g q) (S : Scale q) (s : ℝ) :
    Continuous fun t => G.kernel S t s :=
  (semi_cont (G.stable S)).comp (show Continuous (fun t => (t-s)/S.η) by fun_prop)

theorem kernel_deriv (G : Graded n g q) (S : Scale q) (t s : ℝ) :
    HasDerivAt (G.kernel S t) ((-1/S.η) • (G.kernel S t s * G.stable S)) s := by
  have h := hasDerivAt_exp_smul_const (G.stable S) ((t-s)/S.η)
  exact h.scomp s (((hasDerivAt_id' s).const_sub t).div_const S.η)

end Graded
end ReturnLaws

