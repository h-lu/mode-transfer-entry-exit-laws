module

public import Statement
public import Proofs.GradeEndpoints
public import Proofs.GradeSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Data uniform in the full short interval, including every pair of sections -/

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

structure Corridor (G : Graded n g q) (k : ℕ) (a b h R₀ C₀ M C : ℝ) (S : Scale q) : Prop
    extends G.RegularTail k a b R₀ M S where
  one : 1 ≤ C
  frame_bound : ∀ x ∈ Icc a b, ‖G.frame k S x‖ ≤ M
  frame_back : ∀ x ∈ Icc a b, ‖(G.frame k S x).inverse‖ ≤ M
  reaches : MapsTo (S.x G.c) (Icc (-R₀) R₀) (Icc a b)
  middle : OnPairs (-R₀) R₀ fun s t => ‖G.inside k R₀ C₀ S t s‖ ≤ C/S.e
  sections : ∀ x y, G.Ends a b h x y → G.Endpoint k a b M S x ∧ G.Endpoint k a b M S y

theorem Short.corridor (hs : G.Short k a b) (hh : 0 < h) (hr : ScaleRange k ζ L) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ R₀ : ℝ in atTop, ∀ᶠ C₀ : ℝ in atTop,
      ∀ᶠ C : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, G.Corridor k a b h R₀ C₀ M C S := by
  have hf (x) (hx : x ∈ Icc a b) := (hs.near hx (gradeOrder k)).self_of_nhds.2
    (gradeOrder k) le_rfl
  filter_upwards [hs.regular_tail hr,hs.endpoints hh ζ L,
    G.section_sup k ζ L (F := G.frameAt (gradeOrder k)) (u := a) (v := b)
      (fun _ hx => (hf _ hx).basis_smooth.continuousAt),
    G.section_sup k ζ L (F := fun p => (G.frameAt (gradeOrder k) p).inverse) (u := a) (v := b)
      (fun _ hx => ((hf _ hx).invertible.contDiffAt_map_inverse (n := 1)).continuousAt.comp
        (hf _ hx).basis_smooth.continuousAt)] with M hM he h₁ h₂
  filter_upwards [hM,eventually_gt_atTop (0:ℝ)] with R₀ ht hp
  filter_upwards [hs.middle hr hp] with C₀ hm
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with C hm hc
  filter_upwards [ht,he,h₁,h₂,hm,hs.segment hr hp] with S hT hS hf' hi hmid hg
  exact ⟨hT,hc,hf',hi,hg.lives,hmid,hS⟩

def between (G : Graded n g q) (a b : ℝ) (S : Scale q) :=
  Icc (S.t G.c a) (S.t G.c b)

theorem between_iff (ha : 0 < S.α) :
    t ∈ G.between a b S ↔ S.x G.c t ∈ Icc a b := by
  rw [between,mem_Icc,← (x_mono ha G.c).le_iff_le,← (x_mono ha G.c).le_iff_le (a := t),
    x_t ha,x_t ha,mem_Icc]

theorem between_point (ha : 0 < S.α) (hx : x ∈ Icc a b) :
    S.t G.c x ∈ G.between a b S := ⟨(t_mono ha G.c).monotone hx.1,(t_mono ha G.c).monotone hx.2⟩

theorem left_wing (ha : 0 < S.α) (hp : 0 < R₀) (hs : s ∈ G.between a b S)
    (ht : t ∈ G.between a b S) (hst : s < t) (hr : t ≤ -R₀) :
    G.Wing a b R₀ S (-1) s t := by
  refine ⟨hst,fun x hx => ⟨?_,(between_iff ha).mp
    (show x ∈ G.between a b S from ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩)⟩,?_⟩
  · exact (le_neg.mpr (hx.2.trans hr)).trans (neg_le_abs x)
  intro x hx
  exact Real.sign_of_neg ((hx.2.trans hr).trans_lt (neg_lt_zero.mpr hp))

theorem right_wing (ha : 0 < S.α) (hp : 0 < R₀) (hs : s ∈ G.between a b S)
    (ht : t ∈ G.between a b S) (hst : s < t) (hr : R₀ ≤ s) :
    G.Wing a b R₀ S 1 s t := by
  refine ⟨hst,fun x hx => ⟨(hr.trans hx.1).trans (le_abs_self _),(between_iff ha).mp
    (show x ∈ G.between a b S from ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩)⟩,?_⟩
  intro x hx
  exact Real.sign_of_pos (hp.trans_le (hr.trans hx.1))

def across (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) :=
  G.carry k S (G.plusRate k R₀ C₀ S) (G.tailScale S)

theorem Wing.left (hw : G.Wing a b R₀ S σ u v) :
    G.There a b R₀ S u := hw.loc _ (left_mem_Icc.mpr hw.span.le)

theorem Wing.right (hw : G.Wing a b R₀ S σ u v) :
    G.There a b R₀ S v := hw.loc _ (right_mem_Icc.mpr hw.span.le)

theorem Wing.strict (hw : G.Wing a b R₀ S σ u v) (hp : 0 < R₀) (x) (hx : x ∈ Ioo u v) :
    R₀ < |x| := by
  have hxl := hw.loc _ (Ioo_subset_Icc_self hx)
  have hh := hw.side _ (Ioo_subset_Icc_self hx)
  rcases lt_or_gt_of_ne (abs_pos.mp (hp.trans_le hxl.1)) with h|h
  · have hv := hw.side v (right_mem_Icc.mpr hw.span.le)
    have hv' := hw.right.1
    rw [← hh,sgn,sgn,Real.sign_of_neg h] at hv
    have hb := sgn_mul_abs v
    rw [sgn,hv,neg_one_mul] at hb
    rw [show |v| = -v from by linarith only [hb]] at hv'
    rw [abs_of_neg h]
    exact hv'.trans_lt (neg_lt_neg hx.2)
  have hu := hw.side u (left_mem_Icc.mpr hw.span.le)
  have hu' := hw.left.1
  rw [← hh,sgn,sgn,Real.sign_of_pos h] at hu
  have hb := sgn_mul_abs u
  rw [sgn,hu,one_mul] at hb
  rw [hb] at hu'
  rw [abs_of_pos h]
  exact hu'.trans_lt hx.1

namespace Corridor
variable (hc : G.Corridor k a b h R₀ C₀ M C S)
include hc

theorem span : a ≤ b := hc.short.center.1.le.trans hc.short.center.2.le
theorem radius_pos : 0 < R₀ := zero_lt_one.trans_le hc.large
theorem alpha : 0 < S.α := hc.phys.tiny.pos
theorem eta : 0 < S.η := hc.phys.tiny.eta_pos

theorem center (ht : t ∈ Icc (-R₀) R₀) : t ∈ G.between a b S :=
  (between_iff hc.alpha).mpr (hc.reaches ht)

theorem lower : -R₀ ∈ G.between a b S :=
  hc.center (left_mem_Icc.mpr (neg_le_self hc.radius_pos.le))

theorem upper : R₀ ∈ G.between a b S :=
  hc.center (right_mem_Icc.mpr (neg_le_self hc.radius_pos.le))

theorem there (ht : t ∈ G.between a b S) (hr : R₀ ≤ |t|) : G.There a b R₀ S t :=
  ⟨hr,(between_iff hc.alpha).mp ht⟩

theorem chain (ht : t ∈ G.between a b S) (hu : u ∈ G.between a b S)
    (hs : s ∈ G.between a b S) :
    G.inside k R₀ C₀ S t u * G.inside k R₀ C₀ S u s = G.inside k R₀ C₀ S t s :=
  hc.phys.carry_chain (T := G.mid S) hc.dim hc.span (hc.phys.plus hc.span _ _)
    ((between_iff hc.alpha).mp ht) ((between_iff hc.alpha).mp hu)
    ((between_iff hc.alpha).mp hs) (G.weights_valid hc.alpha)

theorem across_chain (ht : t ∈ G.between a b S) (hu : G.There a b R₀ S u)
    (hs : s ∈ G.between a b S) :
    G.across k R₀ C₀ S t u * G.across k R₀ C₀ S u s = G.across k R₀ C₀ S t s :=
  hc.phys.carry_chain (T := G.tailScale S) hc.dim hc.span (hc.phys.plus hc.span _ _)
    ((between_iff hc.alpha).mp ht) hu.2 ((between_iff hc.alpha).mp hs) (hc.dilation hu).inv

theorem free (hw : G.Wing a b R₀ S σ u v) :
    G.across k R₀ C₀ S v u = G.outside k S v u := by
  rw [across,outside,carry,carry,← Vplus,
    hc.phys.unbumped hw.left.2 hw.right.2 hw.span.le (hw.strict hc.radius_pos)]

theorem shell (ht : G.There a b R₀ S t) (s : ℝ) :
    G.across k R₀ C₀ S t s =
      liftOp n (G.outerD t).inverse * G.inside k R₀ C₀ S t s * liftOp n (G.outerD s) :=
  G.carry_tail k hc.dim hc.alpha (hc.ne ht) _ _

theorem revert_shell (hw : G.Wing a b R₀ S σ u v) :
    G.inside k R₀ C₀ S v u =
      liftOp n (G.outerD v) * G.outside k S v u * liftOp n (G.outerD u).inverse := by
  rw [← hc.free hw,hc.shell hw.right,← mul_assoc,← mul_assoc,
    (lift_valid hc.dim (G.outer_valid (hc.ne hw.right))).1,one_mul,mul_assoc,
    (lift_valid hc.dim (G.outer_valid (hc.ne hw.left))).1,mul_one]

end Corridor
end Graded
end ReturnLaws
