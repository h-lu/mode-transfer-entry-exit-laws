module

public import Statement
public import Proofs.GradeTailBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform access to the compact charts on arbitrary exterior subintervals -/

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

structure Exterior (G : Graded n g q) (k : ℕ) (a b R₀ M : ℝ) (S : Scale q) : Prop where
  short : G.Short k a b
  phys : G.Physical k a b S
  err : G.Errors k a b M S
  cost : BlockCost n g M
  width : b-a ≤ M
  large : 1 ≤ R₀
  data : ∀ t, R₀ ≤ |t| → S.x G.c t ∈ Icc a b →
    G.TailBox k (sgn t) M (G.seed k S t) (G.point k S t) ∧
    G.tailModel k (sgn t) (G.point k S t) = G.H k S S.e t ∧
    ContDiffAt ℝ ∞ (G.reduced (gradeOrder k)) (S.ξ,S.e,S.x G.c t) ∧
    ‖G.point k S t-G.seed k S t‖ ≤ M*S.α + 1/|t|

theorem Short.exterior (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ R₀ : ℝ in atTop, ∀ᶠ S in G.scales k ζ L,
      G.Exterior k a b R₀ M S := by
  filter_upwards [hs.boxes (L^k),block_cost n g,eventually_ge_atTop (b-a),
    eventually_ge_atTop L] with M hh hc hw hL
  obtain ⟨δ,hδ,hb⟩ := ((show Small fun δ => 0 < δ from self_mem_nhdsWithin).and hh).exists
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (1/δ)] with R₀ hR hu
  filter_upwards [hs.physical hr,hs.errors hr hc,hs.inBox ζ L hδ,hs.reduced_uniform ζ L (gradeOrder k)]
    with S hp he hf hd
  refine ⟨hs,hp,he,hc,hw,hR,fun t ht hx => ?_⟩
  have ht' := zero_lt_one.trans_le (hR.trans ht)
  have hn := abs_pos.mp ht'
  have hseed : G.seed k S t ∈ seeds g q k a b (L^k) :=
    ⟨⟨rfl,rfl,hx⟩,rfl,by simpa [seed] using (hs.coeff_bound hr hf.ok (e := S.e) (by simp))⟩
  have hy : G.point k S t ∈ ball (G.seed k S t) δ := by
    rw [mem_ball,dist_eq_norm,point_dist _ _ hp.tiny.eps,max_lt_iff,max_lt_iff,
      ← one_div,div_lt_iff₀ ht',mul_comm]
    exact ⟨⟨hf.param,hf.small⟩,(div_lt_iff₀ hδ).mp (hu.trans_le ht)⟩
  refine ⟨hb _ (side_mem hn) _ hseed _ hy,hs.point_model hp.tiny.pos hn hx
    (hf.regular _ (by simp) _ hx),(hd _ hx).self_of_nhds,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hL hp.tiny.pos.le
  have h₂ := max_le hf.ok.param_le (hf.ok.eps_small hr hp.tiny.e_one)
  rw [point_dist _ _ hp.tiny.eps,one_div]
  exact max_le ((h₂.trans h₁).trans (le_add_of_nonneg_right (by positivity)))
    (le_add_of_nonneg_left (mul_nonneg hc.pos.le hp.tiny.pos.le))

def There (G : Graded n g q) (a b R₀ : ℝ) (S : Scale q) (t : ℝ) :=
  R₀ ≤ |t| ∧ S.x G.c t ∈ Icc a b

structure Wing (G : Graded n g q) (a b R₀ : ℝ) (S : Scale q) (σ u v : ℝ) : Prop where
  span : u < v
  loc : ∀ t ∈ Icc u v, G.There a b R₀ S t
  side : ∀ t ∈ Icc u v, sgn t = σ

theorem Wing.sub (hw : G.Wing a b R₀ S σ u v) (hi : Icc s t ⊆ Icc u v) (hst : s < t) :
    G.Wing a b R₀ S σ s t :=
  ⟨hst,fun _ hx => hw.loc _ (hi hx),fun _ hx => hw.side _ (hi hx)⟩

def pair (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  ((G.line k S t).r,(G.line k S t).l)


namespace Exterior
variable (hE : G.Exterior k a b R₀ M S)
include hE

theorem pos : 0 < M := hE.cost.pos

theorem radius (ht : G.There a b R₀ S t) : 1 ≤ |t| := hE.large.trans ht.1

theorem ne (ht : G.There a b R₀ S t) : t ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (hE.radius ht))

theorem box (ht : G.There a b R₀ S t) :
    G.TailBox k (sgn t) M (G.seed k S t) (G.point k S t) := (hE.data t ht.1 ht.2).1

theorem model (ht : G.There a b R₀ S t) :
    G.tailModel k (sgn t) (G.point k S t) = G.H k S S.e t := (hE.data t ht.1 ht.2).2.1

theorem good (ht : G.There a b R₀ S t) :
    Good (G.orient (sgn t)) (G.H k S S.e t) 0 := by
  rw [← hE.model ht]
  exact (hE.box ht).good

theorem oriented (ht : G.There a b R₀ S t) : G.Oriented k S t (G.line k S t) :=
  line_spec (hE.ne ht) (hE.good ht)

theorem pick (ht : G.There a b R₀ S t) :
    G.pair k S t = G.tailPair k (sgn t) (G.point k S t) := by
  rw [pair,line_eq (hE.ne ht) (hE.good ht),tailPair,hE.model ht]

theorem smooth (ht : G.There a b R₀ S t) : ContDiffAt ℝ ∞ (G.pair k S) t :=
  line_smooth (hE.ne ht) (hE.data _ ht.1 ht.2).2.2.1 (hE.good ht)

theorem column (ht : G.There a b R₀ S t) : ‖(G.line k S t).r‖ = 1 := (hE.oriented ht).1.2

theorem row (ht : G.There a b R₀ S t) : ‖(G.line k S t).l‖ ≤ M := by
  have h := (hE.box ht).pair.norm
  rw [← hE.pick ht,pair,Prod.norm_def] at h
  exact (le_max_right _ _).trans h

theorem positive (ht : G.There a b R₀ S t) :
    1/M ≤ G.orient (sgn t) (G.pair k S t) := by
  rw [hE.pick ht]
  exact (hE.box ht).pos

theorem distance (ht : G.There a b R₀ S t) :
    ‖G.pair k S t-G.tailPair k (sgn t) (G.seed k S t)‖ ≤ M * (M*S.α+1/|t|) := by
  rw [hE.pick ht]
  exact (hE.box ht).near.trans (mul_le_mul_of_nonneg_left
    (hE.data _ ht.1 ht.2).2.2.2 hE.pos.le)

theorem dilation (ht : G.There a b R₀ S t) :
    Dilation (G.tailScale S t) k S.e M :=
  hE.short.tail_dilation hE.phys.tiny hE.cost (hE.radius ht) (hE.err.dist _ ht.2)

end Exterior
end Graded
end ReturnLaws

