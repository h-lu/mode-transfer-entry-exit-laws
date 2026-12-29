module

public import Statement
public import Proofs.GradeBuffer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar of the central series and exact physical changes of coordinates -/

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

def scalarRead (G : Graded n g q) (k : ℕ) (S : Scale q) (R : ℝ) (A : Op n) :=
  G.modal k S R (A (G.pureCol k S (-R)))

def through (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (u : ℝ) (y : Vec n) (t : ℝ) :=
  G.across k R₀ C₀ S t (S.t G.c u) (G.loadAt k S u y)

theorem scalar_read (hg : g ≤ n) :
    G.central k R₀ C₀ R CK S = G.scalarRead k S R
      (liftOp n (G.outerD R).inverse * G.series k R₀ C₀ R CK S * liftOp n (G.outerD (-R))) := by
  rw [scalarRead,modal_eq,pureCol,mul_apply_eq_comp,mul_apply_eq_comp,fst_lift hg,
    lift_apply,fst_insert hg,snd_upper hg,fuse,map_zero,add_zero]
  rfl

theorem scalar_sub (G : Graded n g q) (k : ℕ) (S : Scale q) (R : ℝ) (A B : Op n) :
    G.scalarRead k S R (A-B) = G.scalarRead k S R A - G.scalarRead k S R B := by
  rw [scalarRead,sub_apply,map_sub]; rfl

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem through_chain (ht : t ∈ G.between a b S) (hs : G.There a b R₀ S s) (y : Vec n) :
    G.across k R₀ C₀ S t s (G.through k R₀ C₀ S u y s) = G.through k R₀ C₀ S u y t := by
  rw [through,← mul_apply_eq_comp,hb.across_chain ht hs hb.u_in]
  rfl

theorem through_free (hw : G.Wing a b R₀ S σ s t) (y : Vec n) :
    G.outside k S t s (G.through k R₀ C₀ S u y s) = G.through k R₀ C₀ S u y t := by
  rw [← hb.free hw,hb.through_chain ((between_iff hb.alpha).mpr hw.right.2) hw.left]

theorem physical (y : Vec n) :
    G.Vplus k R₀ C₀ S v u y = G.unloadAt k S v (G.through k R₀ C₀ S u y (S.t G.c v)) := by
  have hv := hb.outgoing.right
  have hu := hb.incoming.left
  have he := hb.phys.restore (T := G.tailScale S) hb.dim hv.2 hu.2
    (hb.dilation hv).inv (hb.dilation hu).inv (G.plusRate k R₀ C₀ S)
  rw [x_t hb.alpha,x_t hb.alpha] at he
  rw [Vplus,he,mul_apply_eq_comp,mul_apply_eq_comp]
  simp only [unloadAt,through,loadAt,across,tailScale,tailD]

theorem load_est (y : Vec n) : gauge g (G.loadAt k S u y) ≤ M^5 * ‖y‖ :=
  hb.u_end.load_bound hb.short hb.cost hb.alpha hb.in_left y

theorem through_est (ht : G.There a b R₀ S t) (hle : S.t G.c u ≤ t) (y : Vec n) :
    gauge g (G.through k R₀ C₀ S u y t) ≤ M^7 * price k M C S * ‖y‖ := by
  have hm := hb.pos
  have hp := zero_le_one.trans hb.price_large
  refine (hb.cost.gauge_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((G.across k R₀ C₀ S t (S.t G.c u)).le_of_opNorm_le
    (hb.across_bound hb.incoming.left ht hle) _).trans (mul_le_mul_of_nonneg_left
      ((hb.cost.norm_le _).trans (mul_le_mul_of_nonneg_left (hb.load_est y) hm.le)) hp)) hm.le).trans_eq ?_
  ring

theorem modal_est (ht : G.There a b R₀ S t) (A : Op n) (y : Vec n) :
    |G.modal k S t (A y)| ≤ M^3 * ‖A‖ * gauge g y := by
  have hm := hb.pos.le
  refine (hb.modal_bound ht _).trans ((mul_le_mul_of_nonneg_left
    ((hb.cost.gauge_le _).trans (mul_le_mul_of_nonneg_left
      ((A.le_opNorm y).trans (mul_le_mul_of_nonneg_left
        (hb.cost.norm_le _) (norm_nonneg _))) hm)) hm).trans_eq ?_)
  ring

theorem scalar_est (A : Op n) : |G.scalarRead k S R A| ≤ M^3 * ‖A‖ := by
  simpa only [scalarRead,hb.pure_gauge hb.left.left,mul_one] using
    hb.modal_est hb.right.right A (G.pureCol k S (-R))


theorem trunc_matrix :
    ‖G.across k R₀ C₀ S R (-R) - liftOp n (G.outerD R).inverse *
      G.series k R₀ C₀ R CK S * liftOp n (G.outerD (-R))‖ ≤ price k M C S * slack K S.η := by
  rw [hb.shell hb.right.right,← sub_mul,← mul_sub]
  have hl := le_mul_of_one_le_left (zero_le_one.trans hb.lift_large) hb.cost.large
  refine (product_bound (product_bound ((hb.outer hb.right.right).2.trans hl) hb.central_rem)
    ((hb.outer hb.left.left).1.trans hl)).trans_eq ?_
  unfold price
  ring

theorem series_scalar :
    |G.scalarRead k S R (G.across k R₀ C₀ S R (-R)) - G.central k R₀ C₀ R CK S| ≤
      M^3 * price k M C S * slack K S.η := by
  rw [scalar_read hb.dim,← scalar_sub,mul_assoc (M^3)]
  exact (hb.scalar_est _).trans (mul_le_mul_of_nonneg_left hb.trunc_matrix (pow_nonneg hb.pos.le _))

theorem central_est :
    |G.central k R₀ C₀ R CK S| ≤ 2*M^3 * price k M C S := by
  have hp := zero_le_one.trans hb.price_large
  have hm := hb.pos
  have hh := (hb.scalar_est _).trans (mul_le_mul_of_nonneg_left
    (hb.across_bound hb.left.left hb.right.right hb.le) (pow_nonneg hm.le 3))
  have hd := hb.series_scalar.trans (mul_le_of_le_one_right (by positivity) hb.slack_small)
  rw [abs_sub_comm] at hd
  linarith only [(abs_sub_abs_le_abs_sub (G.central k R₀ C₀ R CK S) _).trans hd,hh]

end Buffer
end Graded
end ReturnLaws
