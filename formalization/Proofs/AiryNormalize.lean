module

public import Statement
public import Proofs.AiryFundamental

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two nonamplifying factors after removing the positive growth -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def frameCol (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (Y : ℕ → ℝ → ℝ → ℝ) (x : ℝ) :=
  planeVec (S.pref i x * Y 0 h (S.zeta i x))
    (h^6 * S.data.d i x * Y 0 h (S.zeta i x) + S.σ / S.pref i x * Y 1 h (S.zeta i x))

private theorem scale_id (t p d σ h A B : ℝ) :
    planeVec (p*h⁻¹*A) (h^6*d*h⁻¹*A+σ/p*h*B) =
    Real.exp (-t) • planeVec (p*(h⁻¹*(Real.exp t*A)))
      (h^6*d*(h⁻¹*(Real.exp t*A))+σ/p*(h*(Real.exp t*B))) := by
  rw [Real.exp_neg,planeVec_smul]
  congr 1 <;> field_simp

theorem frameA (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) (hh : 0 < h) :
    S.column i h ai x = Real.exp (-(rise (S.zeta i x)/h^6)) • S.frameCol i h colA x := by
  simp only [column,value,velocity,frameCol,colA,amp_zero,amp_one hh,aNorm,rise_scale _ hh]
  exact scale_id _ _ _ _ _ _ _

theorem frameB (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) (hh : 0 < h) :
    S.column i h bi x = Real.exp (rise (S.zeta i x)/h^6) • S.frameCol i h colB x := by
  simp only [column,value,velocity,frameCol,colB,amp_zero,amp_one hh,bNorm,rise_scale _ hh]
  simpa only [neg_neg] using scale_id (-(rise (S.zeta i x)/h^6)) (S.pref i x)
    (S.data.d i x) S.σ h (bi 0 (S.zeta i x / h^4)) (bi 1 (S.zeta i x / h^4))

def attenuation (h G u : ℝ) := Real.exp ((u-G)/h^6)

theorem attenuation_le (hh : 0 < h) (hu : u ≤ v) : |attenuation h v u| ≤ 1 := by
  rw [attenuation,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)

private theorem combine (h G x y σ : ℝ) (X Y : Op 2) :
    Real.exp (-G/h^6) • σ • ((Real.exp (-(y/h^6)) * Real.exp (x/h^6)) • X -
        (Real.exp (y/h^6) * Real.exp (-(x/h^6))) • Y) =
    σ • (attenuation h G (-(y-x)) • X - attenuation h G (y-x) • Y) := by
  rw [smul_comm _ σ,smul_sub,smul_smul,smul_smul,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add]
  unfold attenuation
  ring_nf

theorem normalized (hh : 0 < h) (hs : s ∈ S.span i) (ht : t ∈ S.span i) :
    let Δ := rise (S.zeta i t) - rise (S.zeta i s)
    let G := ∫ x in s..t, positiveRoot i.Q x
    normEvol (A (S.model i h)) (positiveRoot i.Q) (h^6) t s =
      S.σ • (attenuation h G (-Δ) • plane (S.frameCol i h colA t) (S.frameCol i h colB s) -
        attenuation h G Δ • plane (S.frameCol i h colB t) (S.frameCol i h colA s)) := by
  rw [normEvol,transfer hh hs ht,S.frameA i t hh,S.frameA i s hh,S.frameB i t hh,
    S.frameB i s hh,plane_smul,plane_smul]
  exact combine _ _ _ _ _ _ _

end Side

end Airy
end ReturnLaws
