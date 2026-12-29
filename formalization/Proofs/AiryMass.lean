module

public import Statement
public import Proofs.AiryEnvelope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An integrable majorant uniform through a moving turn -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

theorem Control.distance (hc : S.Control i M) (hx : x ∈ S.span i) :
    |x-S.turn i| ≤ M*|i.Q x| := by
  rw [← factor hx,abs_mul,abs_mul,S.abs_sign,one_mul,abs_of_pos (S.quotient_pos i x hx)]
  exact (le_mul_of_one_le_right (abs_nonneg _) (hc.minq x hx)).trans_eq (by ring)

theorem Control.span_mass (hc : S.Control i M) (hh : 0 < h) (hu : h ≤ 1)
    (hs : s ∈ S.span i) (ht : t ∈ S.span i) (hst : s ≤ t) (hsq : σ^2 = 1)
    (hσ : ∀ x ∈ Icc s t, σ*(x-S.turn i) = |x-S.turn i|) :
    (∫ x in s..t, (envelope i.Q h x)^2) ≤ 4*M*Real.sqrt (b-a+1) := by
  let F (x : ℝ) := σ*(x-S.turn i)+h^4
  let R (x : ℝ) := 2*M*σ*Real.sqrt (F x)
  have hm := hc.large
  have hp : 0 < M := by linarith
  have hn (x) (hx : x ∈ Icc s t) : 0 < F x := by
    unfold F
    rw [hσ x hx]; positivity
  have hsub : Icc s t ⊆ S.span i := Icc_subset_Icc hs.1 ht.2
  have hd (x) (hx : x ∈ Icc s t) :
      HasDerivWithinAt R (M / Real.sqrt (F x)) (Icc s t) x := by
    have hv : HasDerivWithinAt F σ (Icc s t) x := by
      simpa only [mul_one] using ((((hasDerivAt_id' x).hasDerivWithinAt (s := Icc s t)).sub_const
        (S.turn i)).const_mul σ).add_const (h^4)
    apply ((hv.sqrt (hn x hx).ne').const_mul (2*M*σ)).congr_deriv
    have he := hn x hx
    field_simp
    simp [hsq]
  have hg : ContinuousOn (fun x => M / Real.sqrt (F x)) (Icc s t) := by
    have hf : Continuous F := by unfold F; fun_prop
    exact continuousOn_const.div hf.sqrt.continuousOn fun x hx => (Real.sqrt_pos.mpr (hn x hx)).ne'
  have hb (x) (hx : x ∈ Icc s t) : |R x| ≤ 2*M*Real.sqrt (b-a+1) := by
    have hx' := S.sub i (hsub hx)
    have hy' := S.sub i (S.center i)
    have hl := pow_le_one₀ hh.le hu (n := 4)
    have ha : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,hsq,Real.sqrt_one]
    unfold R
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*M),
      ha,mul_one,abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    unfold F
    rw [hσ x hx]
    exact add_le_add (abs_le.mpr ⟨by linarith [hx'.1,hy'.2],by linarith [hx'.2,hy'.1]⟩) hl
  have hw : ContinuousOn (fun x => (envelope i.Q h x)^2) (S.span i) := (envelope_cont (S.continuous_Q i) hh).pow 2
  have hi := intervalIntegral.integral_mono_on (μ := volume) hst
    (hw.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    (hg.mono (by rw [uIcc_of_le hst])).intervalIntegrable (fun x hx => by
      dsimp [F]
      rw [hσ x hx]
      exact envelope_square hh hm (hc.distance (hsub hx)))
  rw [interval_delta hg hd (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)] at hi
  exact hi.trans (by linarith [(abs_le.mp (hb s (left_mem_Icc.mpr hst))).1,
    (abs_le.mp (hb t (right_mem_Icc.mpr hst))).2])

def mass (a b M : ℝ) := 8*M*Real.sqrt (b-a+1)

theorem Control.mass_bound (hc : S.Control i M) (hh : 0 < h) (hu : h ≤ 1) :
    OnPairs (S.start i) (S.stop i) fun s t =>
      (∫ x in s..t, (envelope i.Q h x)^2) ≤ mass a b M := by
  intro s hs t ht
  have hw : ContinuousOn (fun x => (envelope i.Q h x)^2) (S.span i) := (envelope_cont (S.continuous_Q i) hh).pow 2
  have hl := hc.span_mass hh hu (S.first i) (S.center i) (S.left i).le
    (by norm_num : (-1:ℝ)^2 = 1) (fun x hx => by rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr hx.2)])
  have hr := hc.span_mass hh hu (S.center i) (S.last i) (S.right i).le
    (by norm_num : (1:ℝ)^2 = 1) (fun x hx => by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hx.1)])
  refine (intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
    (Eventually.of_forall fun x => sq_nonneg _) (hw.mono
      (uIcc_subset_Icc (S.first i) (S.last i))).intervalIntegrable).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hw.mono (uIcc_subset_Icc (S.first i) (S.center i))).intervalIntegrable
    (hw.mono (uIcc_subset_Icc (S.center i) (S.last i))).intervalIntegrable]
  unfold mass
  linarith

end Side

end Airy
end ReturnLaws
