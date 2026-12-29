module

public import Statement
public import Proofs.GradeApprox
public import Proofs.GradeAction
public import Proofs.GradeClip

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform precision for the actual physical map and its clipped loss -/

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

theorem Buffer.accuracy (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v) {A : ℝ}
    (h₁ : edgeCost M^2 ≤ D) (h₂ : 2*M^3 ≤ D) (h₃ : mapCost M ≤ D)
    (h₄ : logAllowance (M^2 * mapCost M) (edgeCost M^2) ≤ D)
    (hs : M^2 * mapCost M * S.η ≤ 1/2) (hp : price k M C S ≤ S.e^(-A))
    (hr : residualCost M * price k M C S * slack K S.η ≤ S.α^(k-1) * Real.exp (-K/S.η)) :
    G.Accuracy k R₀ C₀ K R CK A D S u v := by
  have hm := hb.pos
  have he := hb.eta
  have ha := hb.alpha
  have hd := edgeCost_pos hm
  have ht := mapCost_pos hm
  have hc := hb.b_comp
  have hw := zero_lt_one.trans_le hb.price_large
  refine ⟨hb.early,hb.late,⟨hc.1,hc.2.1.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)),
    hc.2.2.trans (mul_le_mul_of_nonneg_right h₁ zero_le_one)⟩,
    hb.central_est.trans (mul_le_mul h₂ hp hw.le ((by positivity : 0 < 2*M^3).le.trans h₂)),
    (hb.map_error hr).trans ?_,(clipped_error he (by positivity) (by positivity) hs hc
      (hb.test_error hr)).trans (mul_le_mul_of_nonneg_right h₄ he.le)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity)

theorem Short.precision_of_corridor (hs : G.Short k a b) (hh : 0 < h)
    (hr : ScaleRange k ζ L) (hm : 0 < M) (hc : 0 < C) (hp : 0 < R₀)
    (hC : ∀ᶠ S in G.scales k ζ L, G.Corridor k a b h R₀ C₀ M C S) (hK : 0 < K) :
    ∃ R CK, G.Precision k a b h ζ L R₀ C₀ K R CK := by
  obtain ⟨R,CK,hR,hck,hbuf⟩ := hs.buffers hh hr hm hp hC hK
  have hf := price_poly G k ζ L hm hc
  obtain ⟨A,hA,hf'⟩ := hf.rpow
  have hg := ((PolyCost.const (residualCost_pos hm).le).mul hf).absorb_power hs hr K
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).const_mul (M^2 * mapCost M)
  rw [mul_zero] at ht
  obtain ⟨D,hD,h₁,h₂,h₃,h₄⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (edgeCost M^2)).and ((eventually_ge_atTop (2*M^3)).and
      ((eventually_ge_atTop (mapCost M)).and
        (eventually_ge_atTop (logAllowance (M^2 * mapCost M) (edgeCost M^2))))))).exists
  refine ⟨R,CK,hR,hck,A,hA,D,hD,uniform_iff.mpr ?_⟩
  filter_upwards [hbuf,hf',hg,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with S hb hcost hres he u v huv
  exact (hb u v huv).accuracy h₁ h₂ h₃ h₄ he.le hcost hres

theorem Short.precision (hs : G.Short k a b) (hh : 0 < h) (hr : ScaleRange k ζ L) :
    ∀ᶠ R₀ in atTop, 0 < R₀ ∧ G.ActionLaw k a b h ζ L R₀ ∧
      ∀ᶠ C₀ in atTop, 0 < C₀ ∧ ∀ K > 0, ∃ R CK,
        G.Precision k a b h ζ L R₀ C₀ K R CK := by
  obtain ⟨M,hm,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.corridor hh hr)).exists
  filter_upwards [hs.action_law hr hh,ht] with R₀ ha hR
  refine ⟨ha.1,ha.2,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hR] with C₀ hp hC
  obtain ⟨C,hc,hS⟩ := ((eventually_gt_atTop (0:ℝ)).and hC).exists
  exact ⟨hp,fun _ hK => hs.precision_of_corridor hh hr hm hc ha.1 hS hK⟩

end Graded
end ReturnLaws
