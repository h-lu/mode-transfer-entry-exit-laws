module

public import Statement
public import Proofs.GradeDeparture

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Absolute error of the two projections, including the finite central test -/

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

def scalarCost (M : ℝ) :=
  M^3*squeeze M*steady M*M^5 + loadCost M*M^3
def residualCost (M : ℝ) :=
  M^3*steady M*squeeze M*M^7 + scalarCost M*departNorm M

theorem residualCost_pos (hm : 0 < M) : 0 < residualCost M := by
  have := squeeze_pos hm
  have := steady_pos hm
  have := loadCost_pos hm
  have := departNorm_pos hm
  unfold residualCost scalarCost
  positivity

def delivered (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (u : ℝ) (y : Vec n) :=
  G.modal k S R (G.through k R₀ C₀ S u y R)

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem cross_ref :
    G.across k R₀ C₀ S R (-R₀) (G.reference k S (-R) (-R₀)) =
      G.across k R₀ C₀ S R (-R) (G.pureCol k S (-R)) := by
  rw [reference,← hb.free hb.left,← mul_apply_eq_comp,
    hb.across_chain hb.pos_in hb.left.right hb.neg_in]

theorem delivered_est (y : Vec n) :
    |G.delivered k R₀ C₀ R S u y -
      G.arrival k R₀ C₀ R S u y * G.scalarRead k S R (G.across k R₀ C₀ S R (-R))| ≤
      M^3 * price k M C S * (squeeze M * (steady M*M^5*‖y‖) * slack K S.η) := by
  have he : -R₀ ≤ R := (neg_le_self hb.radius_pos.le).trans hb.stretch.le
  have hh := hb.modal_est hb.right.right (G.across k R₀ C₀ S R (-R₀))
    (G.through k R₀ C₀ S u y (-R₀) - G.arrival k R₀ C₀ R S u y • G.reference k S (-R) (-R₀))
  rw [map_sub,map_smul,hb.through_chain hb.pos_in hb.left.right,hb.cross_ref,
    map_sub,map_smul,smul_eq_mul] at hh
  have hm := hb.pos
  have hp := zero_lt_one.trans_le hb.price_large
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (hb.across_bound hb.left.right hb.right.right he) (by positivity))
      (hb.left_reject y) (gauge_nonneg _ _) (by positivity))

theorem delivered_error (y : Vec n) :
    |G.delivered k R₀ C₀ R S u y - G.arrival k R₀ C₀ R S u y * G.central k R₀ C₀ R CK S| ≤
      scalarCost M * price k M C S * slack K S.η * ‖y‖ := by
  have hl := loadCost_pos hb.pos
  have hh := mul_le_mul (hb.arrival_bound y) hb.series_scalar (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_sub] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (hb.delivered_est y) hh).trans_eq
    (by unfold scalarCost; ring))

theorem right_reject (y : Vec n) :
    gauge g (G.through k R₀ C₀ S u y R -
      (G.delivered k R₀ C₀ R S u y / G.refAmp k S R₀ R) • G.reference k S R₀ R) ≤
      squeeze M * (M^7 * price k M C S * ‖y‖) * slack K S.η := by
  have hh := hb.move_decay hb.right (G.through k R₀ C₀ S u y R₀)
  rw [coefficient,hb.through_free hb.right] at hh
  have hp := squeeze_pos hb.pos
  have hm := hb.pos
  have hq := zero_lt_one.trans_le hb.price_large
  have hl := hb.early.le.trans ((neg_le_neg hb.stretch.le).trans (neg_le_self hb.radius_pos.le))
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (hb.through_est hb.right.left hl y) hp.le) hb.right_decay (trail_pos ..).le (by positivity))


theorem delivered_map (y : Vec n) :
    ‖G.Vplus k R₀ C₀ S v u y - G.delivered k R₀ C₀ R S u y • G.departure k R₀ R S v‖ ≤
      M^3*steady M*squeeze M*M^7 * price k M C S * slack K S.η * ‖y‖ := by
  let z := G.through k R₀ C₀ S u y R -
    (G.delivered k R₀ C₀ R S u y / G.refAmp k S R₀ R) • G.reference k S R₀ R
  have hm := hb.pos
  have hs := steady_pos hm
  have hh := (hb.v_end.unload_bound hb.short hb.cost hb.phys.tiny hb.out_right
    (G.outside k S (S.t G.c v) R z)).trans (mul_le_mul_of_nonneg_left
    ((hb.move_bound hb.outgoing z).trans (mul_le_mul_of_nonneg_left (hb.right_reject y) hs.le))
    (by positivity))
  dsimp only [z] at hh
  rw [map_sub,map_smul,hb.through_free hb.outgoing,hb.ref_evol,map_sub,map_smul,
    ← hb.physical,div_eq_mul_inv,mul_smul] at hh
  exact hh.trans_eq (by ring)

theorem residual (y : Vec n) :
    ‖G.Vplus k R₀ C₀ S v u y -
      (G.arrival k R₀ C₀ R S u y * G.central k R₀ C₀ R CK S) • G.departure k R₀ R S v‖ ≤
      residualCost M * price k M C S * slack K S.η * ‖y‖ := by
  have hh := mul_le_mul (hb.delivered_error y) hb.depart_size (norm_nonneg _)
    ((abs_nonneg _).trans (hb.delivered_error y))
  rw [← Real.norm_eq_abs,← norm_smul,sub_smul] at hh
  exact (tri (hb.delivered_map y) hh).trans_eq (by unfold residualCost; ring)

end Buffer
end Graded
end ReturnLaws
