module

public import Statement
public import Proofs.AiryFrameBound
public import Proofs.WeightedKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The model kernel bound and the exact uniform generator error -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def kernelCost (M : ℝ) := 4*(frameCost M)^2

theorem kernelCost_pos (hm : 0 < M) : 0 < kernelCost M := by
  have hv := frameCost_pos hm
  unfold kernelCost
  positivity

def residualCost (M : ℝ) := (M*M)*‖(outer (axis 1) (coordinate 0) : Op 2)‖

theorem residualCost_nonneg (M : ℝ) : 0 ≤ residualCost M :=
  mul_nonneg (mul_self_nonneg _) (norm_nonneg _)

theorem mass_nonneg (a b : ℝ) (hm : 0 < M) : 0 ≤ mass a b M := by
  unfold mass
  positivity

namespace Control
variable {Y Z : ℕ → ℝ → ℝ → ℝ} (hc : S.Control i M)
include hc

theorem rank_bound (hy : Y = colA ∨ Y = colB) (hz : Z = colA ∨ Z = colB)
    (hh : 0 < h) (hu : h ≤ 1) (ht : t ∈ S.span i) (hs : s ∈ S.span i) :
    ‖plane (S.frameCol i h Y t) (S.frameCol i h Z s)‖ ≤
      2*(frameCost M)^2*envelope i.Q h t*envelope i.Q h s := by
  apply (plane_bound _ _).trans
  have hv := frameCost_pos hc.pos
  have hw := envelope_pos i.Q hh t
  calc
    _ ≤ 2*(frameCost M*envelope i.Q h t)*(frameCost M*envelope i.Q h s) := by
      gcongr
      · exact hc.frame hy hh hu ht
      · exact hc.frame hz hh hu hs
    _ = _ := by ring

theorem kernel (hh : 0 < h) (hu : h ≤ 1) :
    OnPairs (S.start i) (S.stop i) fun s t =>
      ‖normEvol (A (S.model i h)) (positiveRoot i.Q) (h^6) t s‖ ≤
        kernelCost M*envelope i.Q h t*envelope i.Q h s := by
  intro s hs t ht
  have ht' : t ∈ S.span i := ⟨hs.1.trans ht.1,ht.2⟩
  have hd := positive_change (S := S) (i := i) hs ht' ht.1
  rw [normalized hh hs ht',norm_smul,Real.norm_eq_abs,S.abs_sign,one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hl := (mul_le_of_le_one_left (norm_nonneg _)
    (attenuation_le hh ((neg_le_abs _).trans_eq hd))).trans
    (hc.rank_bound (Or.inl rfl) (Or.inr rfl) hh hu ht' hs)
  have hr := (mul_le_of_le_one_left (norm_nonneg _)
    (attenuation_le hh ((le_abs_self _).trans_eq hd))).trans
    (hc.rank_bound (Or.inr rfl) (Or.inl rfl) hh hu ht' hs)
  exact (add_le_add hl hr).trans_eq (by unfold kernelCost; ring)

theorem discrepancy (hh : 0 < h) (hx : x ∈ S.span i) :
    ‖(1/h^6) • (A i.Q x - A (S.model i h) x)‖ ≤ residualCost M*h^6 := by
  let P : Op 2 := outer (axis 1) (coordinate 0)
  have hp := pref_pos hx
  have hm := hc.pos
  have he : (1/h^6) • (A i.Q x - A (S.model i h) x) =
      (-(h^6) * (S.data.dd i x / S.pref i x)) • P := by
    have hv : -(h^6) * (S.data.dd i x / S.pref i x) =
        1/h^6 * (i.Q x - S.model i h x) := by
      unfold model
      field_simp
      ring
    rw [hv,A,A,add_sub_add_left_eq_sub]
    unfold P
    module
  have hk : |S.data.dd i x / S.pref i x| ≤ M*M := by
    rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
    apply mul_le_mul (hc.curve x hx) _ (by positivity) hm.le
    rw [← one_div,div_le_iff₀ hp]
    exact hc.floor x hx
  rw [he,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (pow_pos hh 6)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (pow_pos hh 6).le)
    (norm_nonneg P)).trans_eq (by unfold P residualCost; ring)

theorem comparison (hh : 0 < h) (hu : h ≤ 1) :
    Propagator.Comparison (A i.Q) (A (S.model i h)) (positiveRoot i.Q) (envelope i.Q h)
      (h^6) (S.start i) (S.stop i) (kernelCost M) (residualCost M*h^6) (mass a b M) :=
  ⟨A_cont (S.continuous_Q i),A_cont (S.continuous_model i h),S.continuous_root i,
    envelope_cont (S.continuous_Q i) hh,fun x _ => envelope_pos i.Q hh x,
    kernelCost_pos hc.pos,mul_nonneg (residualCost_nonneg M) (pow_pos hh _).le,
    mass_nonneg a b hc.pos,hc.kernel hh hu,fun _ hx => hc.discrepancy hh hx,
    hc.mass_bound hh hu⟩
end Control

end Side

end Airy
end ReturnLaws
