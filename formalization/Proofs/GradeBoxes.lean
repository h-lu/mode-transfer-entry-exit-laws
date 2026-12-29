module

public import Statement
public import Proofs.GradeMatch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform continuity at the center and Lipschitz control in the tails -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def centerSet (G : Graded n g q) (k : ℕ) (R K : ℝ) : Set (Data g q k) :=
  Icc (-R) R ×ˢ {0} ×ˢ {G.c} ×ˢ {0} ×ˢ {0} ×ˢ closedBall 0 K

def farSet (g q k : ℕ) (a b : ℝ) : Set (Data g q k) :=
  sides ×ˢ Icc 0 (b-a) ×ˢ Icc a b ×ˢ {0} ×ˢ {0} ×ˢ {0}

theorem compact_centerSet (G : Graded n g q) (k : ℕ) (R K : ℝ) :
    IsCompact (G.centerSet k R K) :=
  isCompact_Icc.prod (isCompact_singleton.prod (isCompact_singleton.prod
    (isCompact_singleton.prod (isCompact_singleton.prod (isCompact_closedBall _ _)))))

theorem compact_farSet (g q k : ℕ) (a b : ℝ) : IsCompact (farSet g q k a b) :=
  sides_finite.isCompact.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_singleton.prod (isCompact_singleton.prod isCompact_singleton))))

theorem centerSet_mem (G : Graded n g q) (ht : t ∈ Icc (-R) R) (hX : ‖X‖ ≤ K) :
    (t,0,G.c,0,0,X) ∈ G.centerSet k R K :=
  ⟨ht,rfl,rfl,rfl,rfl,by simpa using hX⟩

theorem farSet_mem (g q k : ℕ) (hσ : σ ∈ sides) (hw : w ∈ Icc 0 (b-a)) (hx : x ∈ Icc a b) :
    (σ,w,x,0,0,0) ∈ farSet g q k a b := ⟨hσ,hw,hx,rfl,rfl,rfl⟩

theorem Short.center_smooth (hs : G.Short k a b) (hd : d₀ ∈ G.centerSet k R K) :
    ContDiffAt ℝ ∞ (G.model k) d₀ := by
  rcases d₀ with ⟨t,w,x,ξ,e,X⟩
  obtain ⟨_,rfl,rfl,rfl,rfl,_⟩ := hd
  exact hs.model_smooth (Ioo_subset_Icc_self hs.center) t 0 X

theorem Short.far_smooth (hs : G.Short k a b) (hd : d₀ ∈ farSet g q k a b) :
    ContDiffAt ℝ ∞ (G.model k) d₀ := by
  rcases d₀ with ⟨t,w,x,ξ,e,X⟩
  obtain ⟨_,_,hx,rfl,rfl,rfl⟩ := hd
  exact hs.model_smooth hx t w 0

theorem Short.far_base (hs : G.Short k a b) (hd : d₀ ∈ farSet g q k a b) :
    G.model k d₀ ∈ G.limits a b d₀.1 := by
  rcases d₀ with ⟨t,w,x,ξ,e,X⟩
  obtain ⟨_,hw,hx,rfl,rfl,rfl⟩ := hd
  rw [hs.model_base hx]
  exact G.limit_mem hw hx _


def Far (G : Graded n g q) (k : ℕ) (a b δ γ M : ℝ) :=
  ∀ d ∈ farSet g q k a b, ∀ y ∈ ball d δ,
    Good (G.orient d.1) (G.model k y) γ ∧
    ∀ z ∈ ball d δ, |absc (G.model k y) - absc (G.model k z)| ≤ M * ‖y-z‖

theorem Short.far (hs : G.Short k a b) :
    ∃ γ > 0, ∃ M ≥ 1, ∃ δ > 0, G.Far k a b δ γ M := by
  obtain ⟨D,hD,γ,hg,C,hC,ht⟩ := hs.tubes
  have hk := compact_farSet g q k a b
  have hc := compact_cont hk (f := G.model k) (fun d hd => (hs.far_smooth hd).continuousAt) hD
  obtain ⟨L,hL,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and (compact_lipschitz hk
    (f := G.model k) (fun d hd => (hs.far_smooth hd).of_le (by simp)))).exists
  obtain ⟨δ,hδ,hδc,hδl⟩ := ((show Small (fun δ => 0 < δ) from self_mem_nhdsWithin).and
    (hc.and hl)).exists
  refine ⟨γ,hg,C*L,one_le_mul_of_one_le_of_one_le hC hL,δ,hδ,?_⟩
  intro d hd y hy
  have hu := ht _ hd.1
  have hbase := hs.far_base hd
  have hv (z) (hz : z ∈ ball d δ) : G.model k z ∈ ball (G.model k d) D := by
    rw [mem_ball,dist_eq_norm]
    exact hδc _ hd z hz d (mem_ball_self hδ)
  refine ⟨hu.good _ hbase _ (hv y hy),?_⟩
  intro z hz
  rw [mul_assoc]
  exact (hu.absc _ hbase _ (hv _ hy) _ (hv _ hz)).trans
    (mul_le_mul_of_nonneg_left (hδl d hd y hy z hz) (zero_le_one.trans hC))

theorem Short.center_compare (hs : G.Short k a b) (R K : ℝ) (ht : 0 < tol) :
    Small fun δ => ∀ d ∈ G.centerSet k R K, ∀ y ∈ ball d δ, ∀ z ∈ ball d δ,
      |absc (G.model k y) - absc (G.model k z)| < tol := by
  have he := compact_cont (G.compact_centerSet k R K) (f := fun d => absc (G.model k d))
    (fun d hd => (absc_continuous G.dim_pos).continuousAt.comp
      (hs.center_smooth hd).continuousAt) ht
  simpa only [Real.norm_eq_abs] using he

theorem Short.center_bound (hs : G.Short k a b) (R K : ℝ) :
    ∃ C > 0, ∀ d ∈ G.centerSet k R K, |absc (G.model k d)| ≤ C := by
  have hc : ContinuousOn (fun d => absc (G.model k d)) (G.centerSet k R K) := fun d hd =>
    ((absc_continuous G.dim_pos).continuousAt.comp (hs.center_smooth hd).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := (G.compact_centerSet k R K).exists_bound_of_continuousOn hc
  exact ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun d hd => by
    rw [← Real.norm_eq_abs]
    exact (hC _ hd).trans (le_max_right _ _)⟩

end Graded
end ReturnLaws
