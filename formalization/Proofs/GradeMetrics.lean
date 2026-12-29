module

public import Statement
public import Proofs.GradeExterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth speeds and bounded Lyapunov metrics on each regular wing -/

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

def pCol (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) := (G.line k S t).r
def pRow (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) := (G.line k S t).l
def topOp (G : Graded n g q) (k : ℕ) (S : Scale q) (σ : ℝ) :=
  G.tailTop k σ ∘ G.point k S
def bottomOp (G : Graded n g q) (k : ℕ) (S : Scale q) (σ : ℝ) :=
  G.tailBottom k σ ∘ G.point k S

namespace Exterior
variable (hE : G.Exterior k a b R₀ M S)
include hE

theorem speed_one (ht : G.There a b R₀ S t) : pointSpeed S t ≤ 1 :=
  max_le hE.phys.tiny.alpha ((one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (hE.radius ht))).trans_eq (by norm_num))

theorem speed (ht : G.There a b R₀ S t) : pointSpeed S t ≤ M/|t| := by
  have hp := abs_pos.mpr (hE.ne ht)
  have ha := hE.phys.tiny.pos
  apply max_le
  · exact (le_div_iff₀ hp).mpr ((hE.short.place ha ht.2).2.trans hE.width)
  exact (one_div_le_one_div_of_le hp
    (by rw [sq]; exact le_mul_of_one_le_left hp.le (hE.radius ht))).trans
      (div_le_div_of_nonneg_right hE.cost.large hp.le)

theorem point_diff (ht : G.There a b R₀ S t) :
    ∃ y, HasDerivAt (G.point k S) y t ∧ ‖y‖ ≤ 1 := by
  obtain ⟨y,hy,hu⟩ := G.point_rate k hE.phys.tiny.pos (hE.ne ht)
  exact ⟨y,hy,hu.trans (hE.speed_one ht)⟩

theorem top_eq (ht : G.There a b R₀ S t) (hσ : sgn t = σ) :
    G.topOp k S σ t =
      damp (G.H k S S.e t) (G.f (gradeOrder k) S S.e t/|t|) (G.pCol k S t) (G.pRow k S t) := by
  subst σ
  rw [topOp,Function.comp_apply,tailTop,hE.model ht,G.absc_H _ _ _ (hE.ne ht),
    ← hE.pick ht,pair,pCol,pRow]

theorem bottom_eq (ht : G.There a b R₀ S t) (hσ : sgn t = σ) :
    G.bottomOp k S σ t =
      G.lowerAt k S (G.rate (gradeOrder k) S (S.x G.c t)) (S.x G.c t) := by
  subst σ
  have ha := hE.phys.tiny.pos
  rw [bottomOp,Function.comp_apply,tailBottom,hE.model ht,G.absc_H _ _ _ (hE.ne ht),
    G.rate_eq ha,t_x ha]
  simp only [point,point_height,lowerAt]
  rw [mul_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr (hE.ne ht))]

theorem top_control (hw : G.Wing a b R₀ S σ u v) :
    Lyapunov.Control (G.topOp k S σ) u v M := by
  refine Lyapunov.control_curve hE.cost.large (fun _ ht => hE.point_diff (hw.loc _ ht)) ?_
  intro t ht
  rw [← hw.side t ht]
  exact (hE.box (hw.loc _ ht)).top

theorem bottom_control (hw : G.Wing a b R₀ S σ u v) :
    Lyapunov.Control (G.bottomOp k S σ) u v M := by
  refine Lyapunov.control_curve hE.cost.large (fun _ ht => hE.point_diff (hw.loc _ ht)) ?_
  intro t ht
  rw [← hw.side t ht]
  exact (hE.box (hw.loc _ ht)).bottom

theorem col_smooth (ht : G.There a b R₀ S t) :
    ContDiffAt ℝ ∞ (G.pCol k S) t := (hE.smooth ht).fst

theorem row_smooth (ht : G.There a b R₀ S t) :
    ContDiffAt ℝ ∞ (G.pRow k S) t := (hE.smooth ht).snd


theorem pair_speed (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) :
    ‖deriv (G.pCol k S) t‖ ≤ M*pointSpeed S t ∧
    ‖deriv (G.pRow k S) t‖ ≤ M*pointSpeed S t := by
  have hl := hw.loc _ ht
  have heq : EqOn (G.pair k S) (G.tailPair k σ ∘ G.point k S) (Icc u v) := by
    intro x hx
    rw [hE.pick (hw.loc _ hx),hw.side x hx,Function.comp_apply]
  have hb := (hE.box hl).pair
  rw [hw.side t ht] at hb
  obtain ⟨v',hv,hh⟩ := G.point_rate k hE.phys.tiny.pos (hE.ne hl)
  obtain ⟨hc,hu⟩ := hb.deriv hv hh hE.pos.le
  have hd := ((hE.col_smooth hl).differentiableAt (by simp)).hasDerivAt.prodMk
    ((hE.row_smooth hl).differentiableAt (by simp)).hasDerivAt
  have hd' := hc.hasDerivAt.hasDerivWithinAt.congr heq (heq ht)
  have hr := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hw.span t ht) hd'
    hd.hasDerivWithinAt
  rw [hr,Prod.norm_def,max_le_iff] at hu
  exact hu

theorem line_data (ht : G.There a b R₀ S t) :
    EigenLine (G.H k S S.e t) (G.f (gradeOrder k) S S.e t/|t|)
      (G.pCol k S t) (G.pRow k S t) := (hE.oriented ht).1.1

theorem pair_deriv (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) :
    deriv (G.pRow k S) t (G.pCol k S t) = -G.pRow k S t (deriv (G.pCol k S) t) := by
  have hl := hw.loc _ ht
  have hd := ((hE.row_smooth hl).differentiableAt (by simp)).hasDerivAt.clm_apply
    ((hE.col_smooth hl).differentiableAt (by simp)).hasDerivAt
  have he (x) (hx : x ∈ Icc u v) : G.pRow k S x (G.pCol k S x) = 1 :=
    (hE.line_data (hw.loc _ hx)).2.2
  have hh := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hw.span _ ht)
    hd.hasDerivWithinAt ((hasDerivWithinAt_const t (Icc u v) (1:ℝ)).congr he (he _ ht))
  exact eq_neg_of_add_eq_zero_left hh

end Exterior
end Graded
end ReturnLaws

