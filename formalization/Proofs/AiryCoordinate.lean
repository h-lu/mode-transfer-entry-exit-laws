module

public import Statement
public import Proofs.AiryMean

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Liouville identity and exact derivative of the Langer coordinate -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

/-- The Liouville amplitude and the signed Langer coordinate. -/
def pref (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) :=
  S.mean i x ^ (1/6:ℝ) * S.rootSlope i x ^ (-(1/2):ℝ)

def data (S : Side a b 𝒦) : S.Twice S.pref :=
  (S.meanData.power S.mean_pos (1/6)).mul (S.rootData.power S.root_pos (-(1/2)))

def zeta (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x : ℝ) :=
  S.σ * (x-S.turn i) * S.mean i x ^ (2/3:ℝ)

theorem pref_pos (hx : x ∈ S.span i) : 0 < S.pref i x :=
  mul_pos (Real.rpow_pos_of_pos (S.mean_pos i _ hx) _)
    (Real.rpow_pos_of_pos (S.root_pos i _ hx) _)

theorem zeta_joint (S : Side a b 𝒦) : S.Joint S.zeta := by
  have hc := (S.meanData.first.power S.mean_pos (2/3)).self
  unfold Joint at hc
  exact (continuousOn_const.mul (continuousOn_snd.sub
    (S.cr.comp continuous_fst).continuousOn)).mul hc

theorem pref_sq (hx : x ∈ S.span i) :
    S.pref i x^2 * S.rootSlope i x = S.mean i x ^ (1/3:ℝ) := by
  have hj := S.mean_pos i _ hx
  have hq := S.root_pos i _ hx
  rw [pref,mul_pow,← Real.rpow_mul_natCast hj.le,← Real.rpow_mul_natCast hq.le,
    mul_assoc,← Real.rpow_add_one hq.ne']
  norm_num

theorem zeta_potential (hx : x ∈ S.span i) :
    S.zeta i x = S.pref i x^4 * i.Q x := by
  have hj := S.mean_pos i _ hx
  have hq := S.quotient_pos i _ hx
  have hh := congrArg (fun z : ℝ => z^2) (pref_sq hx)
  rw [mul_pow,← pow_mul,← Real.rpow_mul_natCast hj.le,rootSlope,← Real.rpow_mul_natCast hq.le] at hh
  norm_num at hh
  rw [zeta,← factor hx,← hh]
  ring

theorem zeta_deriv (hx : x ∈ S.span i) :
    HasDerivWithinAt (S.zeta i) (S.σ / S.pref i x^2) (S.span i) x := by
  have hm : S.mean i x + (x-S.turn i)*(2/3) * S.meanData.d i x = S.rootSlope i x :=
    S.rootData.first.mean_identity hx
  have hj := S.mean_pos i _ hx
  have hp := pref_pos hx
  have hd := ((S.meanData.first.power S.mean_pos (2/3)).dx i x hx)
  have hv := (((hasDerivAt_id' x).sub_const (S.turn i)).const_mul S.σ).hasDerivWithinAt
    (s := S.span i)
  apply (hv.mul hd).congr_deriv
  simp only [mul_one]
  have he : S.mean i x ^ (2/3:ℝ) = S.mean i x * S.mean i x ^ ((2:ℝ)/3-1) := by
    rw [mul_comm,← Real.rpow_add_one hj.ne',sub_add_cancel]
  rw [he,eq_div_iff (pow_ne_zero 2 hp.ne')]
  calc
    _ = S.σ * (S.mean i x + (x-S.turn i)*(2/3) * S.meanData.d i x) *
        S.pref i x^2 * S.mean i x ^ ((2:ℝ)/3-1) := by ring
    _ = _ := by
      rw [hm,mul_assoc S.σ _ (_^2),mul_comm (S.rootSlope i x),pref_sq hx,
        mul_assoc,← Real.rpow_add hj]
      norm_num

theorem zeta_zero (S : Side a b 𝒦) (i : (Member a b 𝒦)) : S.zeta i (S.turn i) = 0 := by
  simp [zeta]

end Side

end Airy
end ReturnLaws
