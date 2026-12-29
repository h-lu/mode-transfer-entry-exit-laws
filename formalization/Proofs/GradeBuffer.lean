module

public import Statement
public import Proofs.GradeBounded

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exterior intervals for an arbitrary prescribed depth -/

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

def slack (K η : ℝ) := Real.exp (-(K+1)/η)
def edgeCost (M : ℝ) := transBound M * M
def bLeft (G : Graded n g q) (k : ℕ) (S : Scale q) (u R : ℝ) :=
  Real.exp (∫ t in S.t G.c u..(-R), G.drift k S t) * G.endIn k S u
def bRight (G : Graded n g q) (k : ℕ) (S : Scale q) (v R : ℝ) :=
  Real.exp (∫ t in R..S.t G.c v, G.drift k S t) * G.endOut k S v

theorem slack_pos (K η : ℝ) : 0 < slack K η := Real.exp_pos _
theorem edgeCost_pos (hm : 0 < M) : 0 < edgeCost M := mul_pos (transBound_pos _) hm

structure Buffer (G : Graded n g q) (k : ℕ) (a b h R₀ C₀ M C K R CK : ℝ)
    (S : Scale q) (u v : ℝ) : Prop extends G.Corridor k a b h R₀ C₀ M C S where
  h_pos : 0 < h
  ends : G.Ends a b h u v
  depth : 0 < K
  stretch : R₀ < R
  decay_length : K+1 ≤ decay M * (R-R₀)
  early : S.t G.c u < -R
  late : R < S.t G.c v
  central_rem : ‖G.inside k R₀ C₀ S R (-R) - G.series k R₀ C₀ R CK S‖ ≤
    piecePrice k M C S ^ 3 * slack K S.η

theorem Short.buffers (hs : G.Short k a b) (hh : 0 < h) (hr : ScaleRange k ζ L)
    (hm : 0 < M) (hp : 0 < R₀)
    (hC : ∀ᶠ S in G.scales k ζ L, G.Corridor k a b h R₀ C₀ M C S) (hK : 0 < K) :
    ∃ R CK, R₀ < R ∧ 0 < CK ∧ ∀ᶠ S in G.scales k ζ L,
      ∀ u v, G.Ends a b h u v → G.Buffer k a b h R₀ C₀ M C K R CK S u v := by
  let R := R₀ + (K+1)/decay M
  have hd := decay_pos hm
  have hw : R₀ < R := lt_add_of_pos_right _ (by positivity)
  have hl : K+1 ≤ decay M * (R-R₀) := by
    rw [show R-R₀ = (K+1)/decay M from add_sub_cancel_left ..,mul_div_cancel₀ _ hd.ne']
  obtain ⟨CK,hck,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hs.series_bound hr (hp.trans hw) R₀ C₀ (K+1))).exists
  refine ⟨R,CK,hw,hck,?_⟩
  filter_upwards [hC,hs.coord hr hh R,hk] with S hc hsec he u v huv
  obtain ⟨hu,hv⟩ := hsec _ _ huv
  refine ⟨hc,hh,huv,hK,hw,hl,hu,hv,he _ ?_⟩
  have hi : Icc (-R) R ⊆ G.between a b S :=
    (Icc_subset_Icc hu.le hv.le).trans (huv.scaled hc.alpha)
  exact fun t ht => hc.inside_bound (hi (left_mem_Icc.mpr (ht.1.trans ht.2))) (hi ht) ht.1

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem u_end : G.Endpoint k a b M S u := (hb.sections _ _ hb.ends).1
theorem v_end : G.Endpoint k a b M S v := (hb.sections _ _ hb.ends).2
theorem in_left : u < G.c := by linarith only [hb.ends.1.2,hb.h_pos]
theorem out_right : G.c < v := by linarith only [hb.ends.2.1,hb.h_pos]
theorem r_pos : 0 < R := hb.radius_pos.trans hb.stretch
theorem le : -R ≤ R := neg_le_self hb.r_pos.le

theorem segment : Icc (-R) R ⊆ G.between a b S :=
  (Icc_subset_Icc hb.early.le hb.late.le).trans (hb.ends.scaled hb.alpha)

theorem neg_in : -R ∈ G.between a b S := hb.segment (left_mem_Icc.mpr hb.le)
theorem pos_in : R ∈ G.between a b S := hb.segment (right_mem_Icc.mpr hb.le)
theorem u_in : S.t G.c u ∈ G.between a b S := between_point hb.alpha hb.u_end.mem
theorem v_in : S.t G.c v ∈ G.between a b S := between_point hb.alpha hb.v_end.mem

theorem incoming : G.Wing a b R₀ S (-1) (S.t G.c u) (-R) :=
  left_wing hb.alpha hb.radius_pos hb.u_in hb.neg_in hb.early (neg_le_neg hb.stretch.le)
theorem left : G.Wing a b R₀ S (-1) (-R) (-R₀) :=
  left_wing hb.alpha hb.radius_pos hb.neg_in hb.lower (neg_lt_neg hb.stretch) le_rfl
theorem right : G.Wing a b R₀ S 1 R₀ R :=
  right_wing hb.alpha hb.radius_pos hb.upper hb.pos_in hb.stretch le_rfl
theorem outgoing : G.Wing a b R₀ S 1 R (S.t G.c v) :=
  right_wing hb.alpha hb.radius_pos hb.pos_in hb.v_in hb.late hb.stretch.le
theorem full_right : G.Wing a b R₀ S 1 R₀ (S.t G.c v) :=
  right_wing hb.alpha hb.radius_pos hb.upper hb.v_in (hb.stretch.trans hb.late) le_rfl

theorem slack_small : slack K S.η ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg hb.depth.le zero_le_one)) hb.eta.le)

theorem right_decay : trail M S.η R₀ R ≤ slack K S.η := by
  rw [trail,slack,Real.exp_le_exp,neg_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg hb.decay_length) hb.eta.le

theorem left_decay : trail M S.η (-R) (-R₀) ≤ slack K S.η := by
  simpa only [trail,neg_sub_neg] using hb.right_decay


theorem drift_in :
    1/transBound M ≤ Real.exp (∫ t in S.t G.c u..(-R), G.drift k S t) ∧
    Real.exp (∫ t in S.t G.c u..(-R), G.drift k S t) ≤ transBound M :=
  hb.growth_range hb.incoming (left_mem_Icc.mpr hb.early.le) (right_mem_Icc.mpr hb.early.le)

theorem drift_out :
    1/transBound M ≤ Real.exp (∫ t in R..S.t G.c v, G.drift k S t) ∧
    Real.exp (∫ t in R..S.t G.c v, G.drift k S t) ≤ transBound M :=
  hb.growth_range hb.outgoing (left_mem_Icc.mpr hb.late.le) (right_mem_Icc.mpr hb.late.le)

omit hb in
theorem range_mul (hx : 1/C ≤ x ∧ x ≤ C) (hy : 1/M ≤ y ∧ y ≤ M) (hc : 0 < C) (hm : 0 < M) :
    1/(C*M) ≤ x*y ∧ x*y ≤ C*M := by
  rw [← one_div_mul_one_div]
  have hd := one_div_pos.mpr hm
  have hp := one_div_pos.mpr hc
  exact ⟨mul_le_mul hx.1 hy.1 hd.le (hp.le.trans hx.1),
    mul_le_mul hx.2 hy.2 (hd.le.trans hy.1) hc.le⟩

theorem b_left : 1/edgeCost M ≤ G.bLeft k S u R ∧ G.bLeft k S u R ≤ edgeCost M :=
  range_mul hb.drift_in hb.u_end.left (transBound_pos M) hb.pos

theorem b_right : 1/edgeCost M ≤ G.bRight k S v R ∧ G.bRight k S v R ≤ edgeCost M :=
  range_mul hb.drift_out hb.v_end.right (transBound_pos M) hb.pos

theorem b_factor : G.B k S u v R = G.bLeft k S u R * G.bRight k S v R := by
  unfold B bLeft bRight endIn endOut
  dsimp only
  rw [hb.short.in_factor hb.alpha hb.in_left hb.u_end.good hb.u_end.fixed,
    hb.short.out_factor hb.alpha hb.out_right hb.v_end.good hb.v_end.fixed,Real.exp_add]
  ring

theorem b_range : 1/edgeCost M^2 ≤ G.B k S u v R ∧ G.B k S u v R ≤ edgeCost M^2 := by
  rw [hb.b_factor,sq]
  exact range_mul hb.b_left hb.b_right (edgeCost_pos hb.pos) (edgeCost_pos hb.pos)

theorem b_pos : 0 < G.B k S u v R :=
  (one_div_pos.mpr (pow_pos (edgeCost_pos hb.pos) 2)).trans_le hb.b_range.1

theorem b_comp : Comparable (edgeCost M^2) |G.B k S u v R| 1 := by
  rw [Comparable,abs_of_pos hb.b_pos,mul_one,mul_comm (edgeCost M^2)]
  exact ⟨one_pos,(div_le_iff₀ (pow_pos (edgeCost_pos hb.pos) 2)).mp hb.b_range.1,hb.b_range.2⟩

end Buffer
end Graded
end ReturnLaws
