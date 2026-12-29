module

public import Statement
public import Proofs.GradeEstimate
public import Proofs.GradeLog

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform action comparison, including the central allowance -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem Short.estimate (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hh : 0 < h)
    (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ u v, G.Ends a b h u v →
      IntegralEstimate (G.diff k S) (S.t G.c u) (S.t G.c v) (G.change k S)
        ((∫ t, |G.density k S t|) + tol) tol := by
  obtain ⟨γ,_,M,hM,δ,hδ,hf⟩ := hs.far
  obtain ⟨C,hC,hj⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.jump ζ L)).exists
  let A := M*(L^k+L^k)
  let D := max 1 (b-a)
  let B := M*(D^2+C*D)
  have hL := hr.mult
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 1 ≤ D := le_max_left _ _
  have hb : 0 ≤ B := by unfold B; positivity
  have hd' : b-a ≤ D := le_max_right _ _
  have ht' : 0 < tol/3 := by positivity
  obtain ⟨R,hu,hR⟩ := ((reach k L hδ).and (eventually_gt_atTop (4*A/(tol/3)))).exists
  have hp := hu.pos
  have hlarge : 4*(A/R) < tol/3 := by
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    exact (div_lt_iff₀' ht').mp hR
  let ε := (tol/3)/(2*R)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε*(2*R) = tol/3 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hs.inBox ζ L hδ,hj,hs.core hr R he,hs.log_cost hr hd hd' hb ht',
    hs.coord hr hh R,hs.diff_cont ζ L] with S hS hJ hcore hc hsec hi u v huv
  obtain ⟨hl,hv⟩ := hsec u v huv
  have h₁ := huv.sub (left_mem_Icc.mpr (huv.lt hh).le)
  have h₂ := huv.sub (right_mem_Icc.mpr (huv.lt hh).le)
  have hcost := hc u h₁ v h₂ (neg_pos.mpr (hl.trans (neg_neg_of_pos hp))) (hp.trans hv)
  have hi' := hi.mono (huv.scaled hS.ok.pos)
  refine Action.compare hu.1 hl.le hv.le ha (mul_nonneg hb hS.ok.eta_pos.le)
    hi' (hs.density_cont S) ?_ ?_ hcore ?_
  · exact fun t hmem ht' => hf.current hs hr hu hS hM hJ hC.le hd hd' ht'
      (huv.sub (x_mem hS.ok.pos hmem))
  · exact fun t ht' => hf.density hs hδ hM hu hr hS.ok ht'
  linarith only [he',hlarge,hcost]


theorem Short.growth (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hh : 0 < h)
    (hR : 0 < R) (C : ℝ) (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ u v, G.Ends a b h u v →
      let I := G.change k S
      let B := (∫ t, |G.density k S t|) + tol
      Growth (G.rate (gradeOrder k) S) (G.lam S.ξ) u v S.α I B tol ∧
      Growth (G.plusRate k R C S) (G.lam S.ξ) u v S.α I B tol := by
  have he := half_pos ht
  filter_upwards [hs.estimate hr hh he,G.small_bump hr hR C he,
    (G.scale_xi k ζ L).eventually hs.split,hs.coord hr hh R,G.scale_ok k ζ L,
    hs.reduced_cont ζ L (gradeOrder k),hs.diff_cont ζ L]
    with S hest hsmall hsplit hsec hS hi hj u v huv
  have hp := hS.pos
  have hv := (huv.lt hh).le
  have hm := (t_mono hp G.c).monotone hv
  obtain ⟨hl,hr'⟩ := hsec u v huv
  have hsp (x) (hx : x ∈ Icc u v) := hsplit x (huv.sub hx)
  have h₀ := (hi.mono huv.sub).intervalIntegrable_of_Icc (μ := volume) hv
  have h₁ := (hj.mono (huv.scaled hp)).intervalIntegrable_of_Icc (μ := volume) hm
  have h₂ : IntervalIntegrable (bump g R C S.η) volume (S.t G.c u) (S.t G.c v) :=
    bump_integrable g R C S.η _ _ continuous_id
  have h₃ := (hest u v huv).add hm h₁ h₂ (hsmall _ _ hl hr')
  rw [add_assoc,add_halves] at h₃
  refine ⟨physical_estimate hp G hv h₀ (fun x hx => (hsp x hx).diff hs.subdim hp _)
    ((hest _ _ huv).mono (by gcongr; exact (half_lt_self ht).le) (half_lt_self ht).le),
    physical_estimate hp G hv (plus_integrable hp h₀ R C)
      (fun x hx => (hsp x hx).augmented hs.subdim hp _ _ _) h₃⟩

theorem growth_mono {f g : ℝ → ℝ} (hg : Growth f g u v α x C tol)
    (hc : C ≤ K) (ht : tol ≤ r) : Growth f g u v α x K r :=
  ⟨hg.1,hg.2.1.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)),
    hg.2.2.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩


theorem Short.action_law (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hh : 0 < h) :
    ∀ᶠ R in atTop, 0 < R ∧ G.ActionLaw k a b h ζ L R := by
  obtain ⟨M,hM,hden⟩ := hs.whole hr
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.tails hr hh] with R hR htails
  refine ⟨hR,htails,fun C => ⟨M+1+L^2,by positivity,fun tol ht => ?_⟩⟩
  rw [uniform_iff]
  have hδ := lt_min ht zero_lt_one
  filter_upwards [hs.growth hr hh hR C hδ,G.scale_ok k ζ L,
    (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).eventually (gt_mem_nhds ht),
    (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).eventually (gt_mem_nhds ht)]
    with S hG hS ha he u v huv
  obtain ⟨hi,hb⟩ := hden S hS
  have hp := hS.eps
  have hu : L^2 ≤ M + 1 + L^2 := le_add_of_nonneg_left (by positivity)
  have hl : M+1 ≤ M+1+L^2 := le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨ha,hS.eta_le.trans (mul_le_mul_of_nonneg_right hu (by positivity)),he,hi,
    hb.trans ((le_add_of_nonneg_right zero_le_one).trans hl),
    growth_mono (hG u v huv).2 ((add_le_add hb (min_le_right _ _)).trans hl)
      (min_le_left _ _)⟩

end Graded
end ReturnLaws
