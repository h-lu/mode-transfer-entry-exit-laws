module

public import Statement
public import Proofs.GradeRates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform central comparison with the two moving polynomials -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem Short.density_bound (hs : G.Short k a b) (hr : ScaleRange k ζ L) (R : ℝ) :
    ∃ C > 0, ∀ S, G.ScaleOK k ζ L S →
      ∀ t ∈ Icc (-R) R, |G.density k S t| ≤ C := by
  obtain ⟨C,hC,hh⟩ := hs.center_bound R (L^k)
  refine ⟨C+C,by positivity,fun S hS t ht => ?_⟩
  have h₀ := hs.coeff_bound hr hS (e := 0) (by simp)
  have h₁ := partial_norm h₀ (hs.coeff_bound hr hS (e := S.e) (by simp)) G
  rw [density,hs.p_one,hs.p_zero]
  exact (abs_sub _ _).trans (add_le_add (hh _ (G.centerSet_mem ht h₁))
    (hh _ (G.centerSet_mem ht h₀)))

theorem Short.center_small (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (R : ℝ) (hδ : 0 < δ) :
    ∀ᶠ S in G.scales k ζ L, S.α < δ ∧ S.α ≤ 1 ∧ ∀ t ∈ Icc (-R) R,
      S.x G.c t ∈ Icc a b ∧ dist (S.x G.c t) G.c < δ := by
  have hα := tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)
  have hx := hα.mul_const R
  rw [zero_mul] at hx
  filter_upwards [G.scale_ok k ζ L,hα.eventually (gt_mem_nhds hδ),
    hα.eventually (gt_mem_nhds zero_lt_one),hx.eventually (gt_mem_nhds hδ),
    hx.eventually (gt_mem_nhds (sub_pos.mpr hs.center.1)),
    hx.eventually (gt_mem_nhds (sub_pos.mpr hs.center.2))]
    with S hS h₀ h₁ hd hl hu
  refine ⟨h₀,h₁.le,fun t ht => ?_⟩
  have he : |S.α*t| ≤ S.α*R := by
    rw [abs_mul,abs_of_pos hS.pos]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) hS.pos.le
  rw [Scale.x,Real.dist_eq,add_sub_cancel_left]
  exact ⟨⟨by linarith only [(abs_le.mp he).1,hl],by linarith only [(abs_le.mp he).2,hu]⟩,
    he.trans_lt hd⟩

theorem center_ball (hδ : 0 < δ) (ha : 0 < S.α) (ha' : S.α < δ) (hξ : ‖S.ξ‖ < δ)
    (he : |e| < δ) (ht : dist (S.x G.c t) G.c < δ) (hX : ‖X-Y‖ < δ) :
    (t,S.α,S.x G.c t,S.ξ,e,X) ∈ ball (t,0,G.c,0,0,Y) δ := by
  simp only [mem_ball,Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,
    abs_of_pos ha,max_lt_iff]
  exact ⟨hδ,ha',ht,hξ,he,by rwa [dist_eq_norm]⟩


theorem Short.core (hs : G.Short k a b) (hr : ScaleRange k ζ L) (R : ℝ) (htol : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ t ∈ Icc (-R) R, |G.diff k S t - G.density k S t| ≤ tol := by
  obtain ⟨δ,hδ,hd⟩ := ((show Small fun d => 0 < d from self_mem_nhdsWithin).and
    (hs.center_compare R (L^k) (half_pos htol))).exists
  obtain ⟨C,hC,hj⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.jump ζ L)).exists
  have he := (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).const_mul C
  rw [mul_zero] at he
  filter_upwards [hs.inBox ζ L hδ,hj,hs.center_small hr R hδ,he.eventually (gt_mem_nhds hδ)]
    with S hb hj' hh he' t ht
  obtain ⟨hx,hx'⟩ := hh.2.2 t ht
  have hv (e : ℝ) (he : e ∈ ({0,S.e} : Set ℝ)) (Y : Coeff g k)
      (hY : ‖Y‖ ≤ L^k) (hy : ‖G.coeffs k S e-Y‖ < δ) :
      |G.f (gradeOrder k) S e t - absc (G.model k (t,0,G.c,0,0,Y))| < tol/2 := by
    rw [f,hs.F_model hb.ok.pos hx (hb.regular e he _ hx)]
    exact hd _ (G.centerSet_mem ht hY) _
      (center_ball hδ hb.ok.pos hh.1 hb.param (hb.slice he) hx' hy) _ (mem_ball_self hδ)
  have h₀ := hs.coeff_bound hr hb.ok (e := 0) (by simp)
  have h₁ := partial_norm h₀ (hs.coeff_bound hr hb.ok (e := S.e) (by simp)) G
  have ha := hv 0 (by simp) _ h₀ (by simpa)
  have hi := hv S.e (by simp) _ h₁ ((hj'.central hb.ok hC.le hh.2.1).trans_lt he')
  rw [diff,density,hs.p_one,hs.p_zero,retained]
  rw [abs_lt] at ha hi
  rw [abs_le]
  constructor <;> linarith only [ha,hi]

end Graded
end ReturnLaws
