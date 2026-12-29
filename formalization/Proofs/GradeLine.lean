module

public import Statement
public import Proofs.GradeFar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smoothness of the actual oriented lines, also at the outer sections -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem constant_side (ht : t ≠ 0) :
    ∀ᶠ y in 𝓝 t, y ≠ 0 ∧ sgn y = sgn t ∧ (y < 0 ↔ t < 0) := by
  rcases lt_or_gt_of_ne ht with h|h
  · filter_upwards [gt_mem_nhds h] with y hy
    have hh : y < 0 := hy
    simp [hh.ne,sgn,Real.sign_of_neg hh,Real.sign_of_neg h,hh,h]
  filter_upwards [lt_mem_nhds h] with y hy
  have hh : 0 < y := hy
  simp [hh.ne',sgn,Real.sign_of_pos hh,Real.sign_of_pos h,hh.not_gt,h.not_gt]

theorem abs_smooth (ht : t ≠ 0) : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) t :=
  contDiffAt_id.abs ht

theorem outer_smooth (G : Graded n g q) (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ G.outerD t := by
  unfold outerD
  apply array_smooth
  intro i j
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    let u := if t < 0 then G.lo else G.hi
    have hc : ContDiffAt ℝ ∞ (fun y : ℝ => |y|^G.level i / |y|^G.level u) t :=
      ((abs_smooth ht).pow _).div ((abs_smooth ht).pow _) (pow_ne_zero _ (abs_ne_zero.mpr ht))
    apply hc.congr_of_eventuallyEq
    filter_upwards [constant_side ht] with y hy
    simp only [power,u,hy.2.2,zpow_sub₀ (abs_ne_zero.mpr hy.1),zpow_natCast,zpow_natCast]
  simp only [ite_eq_right hij]
  exact contDiffAt_const

theorem H_smooth (ht : t ≠ 0)
    (hd : ContDiffAt ℝ ∞ (G.reduced (gradeOrder k)) (S.ξ,e,S.x G.c t)) :
    ContDiffAt ℝ ∞ (G.H k S e) t := by
  have hs : ContDiffAt ℝ ∞ (fun y => G.star (gradeOrder k) S.ξ e (S.x G.c y)) t :=
    hd.comp t (f := fun y => (S.ξ,e,S.x G.c y)) (by unfold Scale.x; fun_prop)
  have hf : ContDiffAt ℝ ∞ (G.F (gradeOrder k) S e) t := by
    unfold F
    exact (contDiffAt_const (c := 1/S.α)).smul
      (((contDiffAt_const (c := (G.weights S.α).inverse)).mul
      (hs.sub (contDiffAt_const (c := G.lc • (1 : Op g))))).mul (contDiffAt_const (c := G.weights S.α)))
  have ho := G.outer_smooth ht
  have hi : ContDiffAt ℝ ∞ (fun y => (G.outerD y).inverse) t :=
    (inversePair_iff.mp (G.outer_valid ht)).contDiffAt_map_inverse.comp t ho
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ => 1/|y|) t :=
    contDiffAt_const.div (abs_smooth ht) (abs_ne_zero.mpr ht)
  exact hr.smul ((hi.mul hf).mul ho)


theorem oriented_iff (G : Graded n g q) (k : ℕ) (S : Scale q) (ht : t ≠ 0) (y : Line g) :
    G.Oriented k S t y ↔ Selected (G.orient (sgn t)) (G.H k S S.e t) (y.r,y.l) := by
  rw [Oriented,Selected,G.absc_H _ _ _ ht]
  rcases lt_or_gt_of_ne ht with h|h
  · simp only [orient,sgn,Real.sign_of_neg h,ite_eq_left h,ite_eq_left (by norm_num : (-1:ℝ) < 0)]
    rfl
  simp only [orient,sgn,Real.sign_of_pos h,ite_eq_right h.not_gt,
    ite_eq_right (by norm_num : ¬(1:ℝ) < 0)]
  rfl

theorem line_spec (ht : t ≠ 0) (hu : Good (G.orient (sgn t)) (G.H k S S.e t) 0) :
    G.Oriented k S t (G.line k S t) := by
  obtain ⟨y,hy⟩ := hu.2
  let z : Line g := ⟨y.1,y.2⟩
  have hz : G.Oriented k S t z := (G.oriented_iff k S ht z).mpr hy
  exact Classical.epsilon_spec (p := G.Oriented k S t) ⟨z,hz⟩

theorem line_eq (ht : t ≠ 0) (hu : Good (G.orient (sgn t)) (G.H k S S.e t) 0) :
    ((G.line k S t).r,(G.line k S t).l) = choose (G.orient (sgn t)) (G.H k S S.e t) :=
  hu.selected.unique hu.1 ((G.oriented_iff k S ht (G.line k S t)).mp (line_spec ht hu))

theorem line_smooth (ht : t ≠ 0)
    (hd : ContDiffAt ℝ ∞ (G.reduced (gradeOrder k)) (S.ξ,S.e,S.x G.c t))
    (hu : Good (G.orient (sgn t)) (G.H k S S.e t) 0) :
    ContDiffAt ℝ ∞ (fun y => ((G.line k S y).r,(G.line k S y).l)) t := by
  have hh := H_smooth (k := k) (G := G) (S := S) (e := S.e) ht hd
  obtain ⟨hc,γ,hg,he⟩ := hu.local_choice
  apply (hc.comp t hh).congr_of_eventuallyEq
  filter_upwards [constant_side ht,hh.continuousAt.eventually he] with y hy hY
  rw [← hy.2.1] at hY
  rw [Function.comp_apply,← hy.2.1]
  exact line_eq (k := k) (G := G) (S := S) hy.1 (hY.mono hg.le)

end Graded
end ReturnLaws
