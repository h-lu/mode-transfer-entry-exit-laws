module

public import Statement
public import Proofs.GradePolynomial
public import Proofs.GradeCorridor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Polynomial envelope common to the central, exterior and physical coordinates -/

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

def liftPrice (k : ℕ) (M : ℝ) (S : Scale q) := M^4/S.e^(2*k)
def piecePrice (k : ℕ) (M C : ℝ) (S : Scale q) :=
  1 + C/S.e + liftPrice k M S * (M*steady M*M) * liftPrice k M S
def price (k : ℕ) (M C : ℝ) (S : Scale q) :=
  M * liftPrice k M S * piecePrice k M C S ^ 3 * (M * liftPrice k M S)

theorem price_poly (G : Graded n g q) (k : ℕ) (ζ L : ℝ) (hm : 0 < M) (hc : 0 < C) :
    G.PolyCost k ζ L (price k M C) := by
  have hl : G.PolyCost k ζ L (liftPrice k M) :=
    PolyCost.div (by positivity : 0 ≤ M^4) (2*k)
  have hd : G.PolyCost k ζ L (fun S => C/S.e) := by
    simpa only [pow_one] using (PolyCost.div (G := G) (k := k) (ζ := ζ) (L := L) hc.le 1)
  have h := steady_pos hm
  have hp : G.PolyCost k ζ L (piecePrice k M C) :=
    ((PolyCost.const zero_le_one).add hd).add
      ((hl.mul (PolyCost.const (by positivity : 0 ≤ M*steady M*M))).mul hl)
  have hh := (PolyCost.const hm.le).mul hl
  exact (hh.mul (hp.pow 3)).mul hh

theorem product_bound {A B : Op n} (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ y) :
    ‖A * B‖ ≤ x*y := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _)
      ((norm_nonneg _).trans ha))

namespace Corridor
variable (hc : G.Corridor k a b h R₀ C₀ M C S)
include hc

theorem lift_large : 1 ≤ liftPrice k M S :=
  hc.phys.tiny.cost (one_le_pow₀ hc.cost.large) (2*k)

theorem piece_large : 1 ≤ piecePrice k M C S := by
  have hp := hc.pos
  have he := hc.phys.tiny.eps
  have hh := steady_pos hp
  have hl := zero_lt_one.trans_le hc.lift_large
  unfold piecePrice
  exact le_trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hc.one) he.le))
    (le_add_of_nonneg_right (by positivity))

theorem price_large : 1 ≤ price k M C S := by
  have hh := one_le_mul_of_one_le_of_one_le hc.cost.large hc.lift_large
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh
    (one_le_pow₀ hc.piece_large)) hh

theorem outer (ht : G.There a b R₀ S t) :
    ‖liftOp n (G.outerD t)‖ ≤ liftPrice k M S ∧
      ‖liftOp n (G.outerD t).inverse‖ ≤ liftPrice k M S := by
  have he := hc.phys.tiny.eps
  have hl := hc.phys.tiny.cost hc.cost.large k
  have hh := hc.short.outer_norm he (hc.radius ht) (hc.err.dist _ ht.2)
  have hd := div_le_div_of_nonneg_right hc.cost.array_le (pow_nonneg he.le k)
  have h : M/S.e^k ≤ dilationCost k S.e M := by
    rw [dilationCost,sq]
    exact le_mul_of_one_le_left (zero_le_one.trans hl) hl
  have hg : Dilation (G.outerD t) k S.e M := ⟨G.outer_valid (hc.ne ht),
    hh.1.trans (hd.trans h), hh.2.trans (hd.trans h)⟩
  exact hg.cost hc.cost hc.phys.tiny

theorem outside_bound (hw : G.Wing a b R₀ S σ u v) :
    ‖G.outside k S v u‖ ≤ M * steady M * M := by
  have hp := hc.pos
  have hg := steady_pos hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  have hz := hc.travel hw hw.left.2 z
  have hh := hc.propagation hw hz v (right_mem_Icc.mpr hw.span.le)
  rw [hc.outside_initial hw.left,one_apply_eq_self] at hh
  rw [mul_assoc _ M ‖z‖,mul_assoc]
  exact (hc.cost.norm_le _).trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (hc.cost.gauge_le _) hg.le)) hp.le)

theorem piece_outer (hw : G.Wing a b R₀ S σ u v) :
    ‖G.inside k R₀ C₀ S v u‖ ≤ piecePrice k M C S := by
  rw [hc.revert_shell hw]
  have hp := hc.pos
  have hh := zero_lt_one.trans_le hc.one
  have he := hc.phys.tiny.eps
  exact (product_bound (product_bound (hc.outer hw.right).1 (hc.outside_bound hw))
    (hc.outer hw.left).2).trans (le_add_of_nonneg_left (by positivity))

theorem piece_inner (hs : s ∈ Icc (-R₀) R₀) (ht : t ∈ Icc s R₀) :
    ‖G.inside k R₀ C₀ S t s‖ ≤ piecePrice k M C S := by
  have hp := hc.pos
  have hh := steady_pos hp
  have hl := zero_lt_one.trans_le hc.lift_large
  exact (hc.middle _ hs _ ht).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity)))

theorem piece_diag (ht : t ∈ G.between a b S) :
    ‖G.inside k R₀ C₀ S t t‖ ≤ piecePrice k M C S := by
  rw [inside,hc.phys.mid_initial hc.dim ((between_iff hc.alpha).mp ht)]
  exact ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hc.piece_large) (fun z => by
    rw [one_apply_eq_self]; exact le_mul_of_one_le_left (norm_nonneg _) hc.piece_large)

theorem piece_combine (hs : s ∈ G.between a b S) (ht : t ∈ G.between a b S)
    (hu : u ∈ Icc s t) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (h₁ : OnPairs s u fun x y => ‖G.inside k R₀ C₀ S y x‖ ≤ L)
    (h₂ : OnPairs u t fun x y => ‖G.inside k R₀ C₀ S y x‖ ≤ K) :
    OnPairs s t fun x y => ‖G.inside k R₀ C₀ S y x‖ ≤ L*K := by
  intro x hx y hy
  by_cases hl : y ≤ u
  · exact (h₁ _ ⟨hx.1,hy.1.trans hl⟩ _ ⟨hy.1,hl⟩).trans
      (le_mul_of_one_le_right (zero_le_one.trans hL) hK)
  by_cases hr : u ≤ x
  · exact (h₂ _ ⟨hr,hx.2⟩ _ hy).trans (le_mul_of_one_le_left (zero_le_one.trans hK) hL)
  have hi : Icc s t ⊆ G.between a b S := Icc_subset_Icc hs.1 ht.2
  rw [← hc.chain (hi ⟨hx.1.trans hy.1,hy.2⟩) (hi hu) (hi hx),mul_comm L]
  exact product_bound (h₂ _ ⟨le_rfl,hu.2⟩ _ ⟨le_of_not_ge hl,hy.2⟩)
    (h₁ _ ⟨hx.1,le_of_not_ge hr⟩ _ ⟨le_of_not_ge hr,le_rfl⟩)

theorem inside_all :
    OnPairs (S.t G.c a) (S.t G.c b)
      fun x y => ‖G.inside k R₀ C₀ S y x‖ ≤ piecePrice k M C S ^ 3 := by
  have hab := (t_mono hc.alpha G.c).monotone hc.span
  have hl := hc.lower
  have hr := hc.upper
  have hp := neg_le_self hc.radius_pos.le
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rw [pow_succ _ 2,sq]
  refine hc.piece_combine ha hb hr
    (one_le_mul_of_one_le_of_one_le hc.piece_large hc.piece_large) hc.piece_large
    (hc.piece_combine ha hr ⟨hl.1,hp⟩ hc.piece_large hc.piece_large ?_
      (fun _ hx _ hy => hc.piece_inner hx hy)) ?_
  · intro x hx y hy
    have hu : x ∈ G.between a b S := ⟨hx.1,hx.2.trans hl.2⟩
    rcases hy.1.eq_or_lt with rfl|hxy
    · exact hc.piece_diag hu
    exact hc.piece_outer (left_wing hc.alpha hc.radius_pos hu
      ⟨hx.1.trans hy.1,hy.2.trans hl.2⟩ hxy hy.2)
  intro x hx y hy
  have hu : x ∈ G.between a b S := ⟨hr.1.trans hx.1,hx.2⟩
  rcases hy.1.eq_or_lt with rfl|hxy
  · exact hc.piece_diag hu
  exact hc.piece_outer (right_wing hc.alpha hc.radius_pos hu ⟨hu.1.trans hy.1,hy.2⟩ hxy hx.1)

theorem inside_bound (hs : s ∈ G.between a b S) (ht : t ∈ G.between a b S) (hst : s ≤ t) :
    ‖G.inside k R₀ C₀ S t s‖ ≤ piecePrice k M C S ^ 3 :=
  hc.inside_all _ hs _ ⟨hst,ht.2⟩

theorem across_bound (hs : G.There a b R₀ S s) (ht : G.There a b R₀ S t) (hst : s ≤ t) :
    ‖G.across k R₀ C₀ S t s‖ ≤ price k M C S := by
  rw [hc.shell ht]
  have hi := hc.inside_bound ((between_iff hc.alpha).mpr hs.2) ((between_iff hc.alpha).mpr ht.2) hst
  have hl := zero_le_one.trans hc.lift_large
  have h := le_mul_of_one_le_left hl hc.cost.large
  exact product_bound (product_bound ((hc.outer ht).2.trans h) hi) ((hc.outer hs).1.trans h)

theorem physical_bound :
    OnPairs a b fun s t => ‖G.Vplus k R₀ C₀ S t s‖ ≤ price k M C S := by
  intro s hs t ht
  have hv : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  let x := S.t G.c s
  let y := S.t G.c t
  have hx : S.x G.c x ∈ Icc a b := by rwa [show S.x G.c x = s from x_t hc.alpha _ _]
  have hy : S.x G.c y ∈ Icc a b := by rwa [show S.x G.c y = t from x_t hc.alpha _ _]
  have hm := G.weights_valid hc.alpha
  have hr := hc.phys.restore (T := G.mid S) hc.dim hy hx hm hm (G.plusRate k R₀ C₀ S)
  rw [← inside,← Vplus] at hr
  have hh := hc.inside_bound (between_point hc.alpha hs) (between_point hc.alpha hv)
    ((t_mono hc.alpha G.c).monotone ht.1)
  have hd := (hc.short.weights_dilation hc.phys.tiny hc.cost).cost hc.cost hc.phys.tiny
  have h₁ : ‖G.into k S (G.mid S y) y‖ ≤ M*liftPrice k M S :=
    product_bound (hc.frame_bound _ hy) hd.1
  have h₂ : ‖G.outOf k S (G.mid S x) x‖ ≤ M*liftPrice k M S :=
    (product_bound hd.2 (hc.frame_back _ hx)).trans_eq (mul_comm _ _)
  have he := product_bound (product_bound h₁ hh) h₂
  change ‖G.into k S (G.mid S y) y * G.inside k R₀ C₀ S y x * G.outOf k S (G.mid S x) x‖ ≤ _ at he
  rw [← hr] at he
  simpa only [x,y,x_t hc.alpha,price] using he

end Corridor
end Graded
end ReturnLaws
