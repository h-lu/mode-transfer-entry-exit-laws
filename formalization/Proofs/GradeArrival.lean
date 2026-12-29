module

public import Statement
public import Proofs.GradeScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Effect of arbitrary incoming data on the transported left column -/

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
open Lyapunov

def ratioCost (M : ℝ) := 2*transBound M * (transError M*steady M) * (1+M)
def squeeze (M : ℝ) := 2*M*(1+M)
def arrivalCost (M : ℝ) :=
  ratioCost M * (steady M*M^5) + transError M * steady M * M^5 + transBound M*M
def loadCost (M : ℝ) := arrivalCost M + edgeCost M * M

theorem squeeze_pos (hm : 0 < M) : 0 < squeeze M := by unfold squeeze; positivity

theorem arrivalCost_pos (hm : 0 < M) : 0 < arrivalCost M := by
  have := transBound_pos M
  have := transError_pos hm
  have := steady_pos hm
  unfold arrivalCost ratioCost
  positivity

theorem loadCost_pos (hm : 0 < M) : 0 < loadCost M :=
  add_pos (arrivalCost_pos hm) (mul_pos (edgeCost_pos hm) hm)

def coefficient (G : Graded n g q) (k : ℕ) (S : Scale q) (s t : ℝ) (y : Vec n) :=
  G.modal k S t (G.outside k S t s y) / G.modal k S t (G.reference k S s t)

def arrival (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (u : ℝ) (y : Vec n) :=
  G.coefficient k S (-R) (-R₀) (G.through k R₀ C₀ S u y (-R))

namespace RegularTail
variable (ht : G.RegularTail k a b R₀ M S) (hw : G.Wing a b R₀ S σ s t)
include ht hw

theorem move_bound (y : Vec n) : gauge g (G.outside k S t s y) ≤ steady M * gauge g y := by
  have hh := ht.propagation hw (ht.travel hw hw.left.2 y) t (right_mem_Icc.mpr hw.span.le)
  rwa [ht.outside_initial hw.left,one_apply_eq_self] at hh

theorem move_error (y : Vec n) :
    |G.modal k S t (G.outside k S t s y) -
      Real.exp (∫ x in s..t, G.drift k S x) * G.modal k S s y| ≤
      transError M * steady M * S.η * gauge g y := by
  have hh := ht.amplitude hw (ht.travel hw hw.left.2 y) (right_mem_Icc.mpr hw.span.le)
  rwa [ht.outside_initial hw.left,one_apply_eq_self] at hh

theorem move_ratio (y : Vec n) :
    |G.coefficient k S s t y - G.modal k S s y| ≤ ratioCost M * S.η * gauge g y := by
  have hh := ht.ratio_error hw (ht.travel hw hw.left.2 y) (right_mem_Icc.mpr hw.span.le)
  rw [ht.outside_initial hw.left,one_apply_eq_self] at hh
  exact hh

theorem move_decay (y : Vec n) :
    gauge g (G.outside k S t s y - G.coefficient k S s t y • G.reference k S s t) ≤
      squeeze M * gauge g y * trail M S.η s t := by
  have hh := ht.reject_decay hw (ht.travel hw hw.left.2 y) (right_mem_Icc.mpr hw.span.le)
  rw [ht.outside_initial hw.left,one_apply_eq_self] at hh
  exact hh

end RegularTail

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem through_in (y : Vec n) :
    G.through k R₀ C₀ S u y (-R) = G.outside k S (-R) (S.t G.c u) (G.loadAt k S u y) := by
  rw [through,hb.free hb.incoming]

theorem arrival_size (y : Vec n) :
    gauge g (G.through k R₀ C₀ S u y (-R)) ≤ steady M*M^5*‖y‖ := by
  rw [hb.through_in,mul_assoc]
  exact (hb.move_bound hb.incoming _).trans (mul_le_mul_of_nonneg_left
    (hb.load_est y) (steady_pos hb.pos).le)

theorem reading (y : Vec n) :
    |G.modal k S (S.t G.c u) (G.loadAt k S u y) - G.endIn k S u * G.row S.ξ u y| ≤
      M*S.η*‖y‖ := by
  rw [hb.short.in_apply hb.alpha hb.in_left hb.u_end.good]
  have hh := (ContinuousLinearMap.le_of_opNorm_le _ hb.u_end.row_diff y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.phys.tiny.e_eta hb.pos.le)
      (norm_nonneg y))
  rwa [sub_apply,smul_apply,smul_eq_mul,Real.norm_eq_abs] at hh


theorem arrival_error (y : Vec n) :
    |G.arrival k R₀ C₀ R S u y - G.bLeft k S u R * G.row S.ξ u y| ≤
      arrivalCost M * S.η * ‖y‖ := by
  have hm := hb.pos
  have ht := transBound_pos M
  have he := transError_pos hm
  have hs := steady_pos hm
  have hv := hb.eta
  have hr : 0 < ratioCost M := by unfold ratioCost; positivity
  let w := Real.exp (∫ t in S.t G.c u..(-R), G.drift k S t)
  have h₁ := (hb.move_ratio hb.left _).trans (mul_le_mul_of_nonneg_left
    (hb.arrival_size y) (mul_nonneg hr.le hv.le))
  have h₂ := (hb.move_error hb.incoming _).trans (mul_le_mul_of_nonneg_left
    (hb.load_est y) (by positivity))
  rw [← hb.through_in] at h₂
  have h₃ :
      |w * G.modal k S (S.t G.c u) (G.loadAt k S u y) - G.bLeft k S u R * G.row S.ξ u y| ≤
        transBound M * (M*S.η*‖y‖) := by
    rw [bLeft,mul_assoc (Real.exp _),← mul_sub,abs_mul,abs_of_pos (show 0 < w from Real.exp_pos _)]
    exact mul_le_mul hb.drift_in.2 (hb.reading y) (abs_nonneg _) ht.le
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  unfold arrivalCost
  ring

theorem arrival_bound (y : Vec n) :
    |G.arrival k R₀ C₀ R S u y| ≤ loadCost M * ‖y‖ := by
  have hp := edgeCost_pos hb.pos
  have hh : |G.bLeft k S u R * G.row S.ξ u y| ≤ edgeCost M * (M * ‖y‖) := by
    rw [abs_mul,abs_of_pos ((one_div_pos.mpr hp).trans_le hb.b_left.1),← Real.norm_eq_abs]
    exact mul_le_mul hb.b_left.2 ((G.row S.ξ u).le_of_opNorm_le hb.u_end.row y)
      (norm_nonneg _) hp.le
  have he := (abs_sub_abs_le_abs_sub _ _).trans ((hb.arrival_error y).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (arrivalCost_pos hb.pos).le
      hb.phys.tiny.fast) (norm_nonneg _)))
  unfold loadCost
  linarith only [hh,he]

theorem left_reject (y : Vec n) :
    gauge g (G.through k R₀ C₀ S u y (-R₀) -
      G.arrival k R₀ C₀ R S u y • G.reference k S (-R) (-R₀)) ≤
      squeeze M * (steady M*M^5*‖y‖) * slack K S.η := by
  have hh := hb.move_decay hb.left (G.through k R₀ C₀ S u y (-R))
  rw [hb.through_free hb.left] at hh
  have hp := squeeze_pos hb.pos
  have hm := hb.pos
  have hs := steady_pos hm
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hb.arrival_size y) hp.le)
    hb.left_decay (trail_pos ..).le (by positivity))

end Buffer
end Graded
end ReturnLaws
