module

public import Statement
public import Proofs.ZeroParameter
public import Proofs.FrequencyResolved

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The angular strip and the limiting simple zero -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}

theorem a_eq (D : Oscillator) : D.aStar = D.α 2 := by
  simp [aStar,α,Gaussian.N,mul_comm I]

theorem b_eq (D : Oscillator) : D.bStar = D.β 2 := by
  have hh : Oscillator.z 2 (-3) = -2-2*I := by unfold Oscillator.z; push_cast; ring
  rw [bStar,β,hh]

theorem a_ne (hD : D.Analytic) : D.aStar ≠ 0 := by
  rw [a_eq]; exact hD.α_ne (by constructor <;> norm_num)

theorem b_ne (hD : D.Analytic) : D.bStar ≠ 0 := by
  rw [b_eq]; exact hD.β_ne _

theorem lead_eq (D : Oscillator) (x : ℂ) : lead D x = D.aStar + D.bStar * exp (conjCLE x) := by
  have hh : conjCLE x = x.re-I*x.im := by
    change (starRingEnd ℂ) x = _
    apply Complex.ext <;> simp
  rw [lead,hh]

theorem center (hD : D.Analytic) : ∃ w, D.Center w := by
  let z := -D.aStar / D.bStar
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (a_ne hD)) (b_ne hD)
  refine ⟨conjCLE.symm (log z),?_⟩
  change lead D _ = 0
  rw [lead_eq,ContinuousLinearEquiv.apply_symm_apply,exp_log hz]
  unfold z
  rw [mul_div_cancel₀ _ (b_ne hD),add_neg_cancel]

theorem lead_from (hw : D.Center w) (x : ℂ) :
    lead D x = D.aStar * (1-exp (conjCLE (x-w))) := by
  have hh : D.bStar * exp (conjCLE w) = -D.aStar := by
    rw [eq_neg_iff_add_eq_zero,add_comm,← lead_eq]; exact hw
  rw [lead_eq,show x = w + (x-w) by ring,map_add,exp_add,← mul_assoc,hh]
  ring_nf

theorem lead_cont (D : Oscillator) : Continuous (lead D) := by
  simp_rw [funext (lead_eq D)]
  fun_prop

theorem lead_zero (h : D.Analytic) (hw : D.Center w)
    (hx : |x.im-w.im| ≤ Real.pi) : lead D x = 0 ↔ x = w := by
  rw [lead_from hw,mul_eq_zero,or_iff_right (a_ne h),sub_eq_zero,eq_comm]
  constructor
  · intro he
    obtain ⟨n,hn⟩ := exp_eq_one_iff.mp he
    have hi := congrArg Complex.im hn
    change ((starRingEnd ℂ) (x-w)).im = _ at hi
    simp at hi
    have ht : |(n:ℝ)| < 1 := by
      rw [abs_lt]
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      constructor <;> apply lt_of_mul_lt_mul_left _ Real.pi_pos.le <;>
        linarith only [hi,h₁,h₂,Real.pi_pos]
    have hn₀ : n = 0 := by
      have ha : |n| < 1 := by exact_mod_cast ht
      rw [abs_lt] at ha
      omega
    rw [hn₀,Int.cast_zero,zero_mul] at hn
    exact sub_eq_zero.mp (conjCLE.map_eq_zero_iff.mp hn)
  rintro rfl
  simp

theorem representative (w : ℂ) (he : 0 < e) (hv : ν ∈ band) :
    ∃ j x, Strip w x ∧ Coord j x e ν := by
  let a := 2*ν*(1/e)-w.im+Real.pi
  let j := ⌊a/(2*Real.pi)⌋
  let t := 2*ν*(1/e)-2*Real.pi*j
  let r := ((ν^2-4)*(1/e)-Real.log (1/e))/2
  refine ⟨j,⟨r,t⟩,⟨?_,?_⟩,he,hv,rfl,?_⟩
  · change _ ≤ t
    have hh : j*(2*Real.pi) ≤ a := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
    unfold t; unfold a at hh; linarith
  · change t < _
    have hh : a < (j+1:ℝ)*(2*Real.pi) := (div_lt_iff₀ (by positivity)).mp
      (Int.lt_floor_add_one _)
    unfold t; unfold a at hh; linarith
  · change _ = _ + t
    unfold t; ring

theorem strip_le (hx : Strip w x) : |x.im-w.im| ≤ Real.pi := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem in_strip (hx : dist x w < Real.pi) : Strip w x := by
  rw [dist_eq_norm] at hx
  have hh := abs_lt.mp ((abs_im_le_norm (x-w)).trans_lt hx)
  rw [sub_im] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem separation (hD : D.Analytic) (hw : D.Center w) (hδ : 0 < δ) (L : ℝ) :
    ∃ r > 0, ∀ x ∈ closedBall (0:ℂ) L, Strip w x → ‖lead D x‖ < r → dist x w < δ := by
  let S := closedBall (0:ℂ) L ∩ {x | |x.im-w.im| ≤ Real.pi} ∩ {x | δ ≤ dist x w}
  have hs : IsCompact S := ((isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)).inter_right
      (isClosed_le continuous_const (by fun_prop))
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn (lead_cont D).norm.continuousOn
    have hh : lead D x ≠ 0 := by
      intro he
      have heq := (lead_zero hD hw hx.1.2).mp he
      exact hδ.not_ge (by simpa [heq] using (show δ ≤ dist x w from hx.2))
    refine ⟨_,norm_pos_iff.mpr hh,?_⟩
    intro y hy hi hl
    exact lt_of_not_ge fun h => hl.not_ge (hm (show y ∈ S from ⟨⟨hy,strip_le hi⟩,h⟩))
  exact ⟨1,one_pos,fun x hx hi _ => lt_of_not_ge fun h => hn ⟨x,⟨hx,strip_le hi⟩,h⟩⟩

end Atlas

theorem Coord.norm_incident (h : Coord j x e ν) :
    e * ‖incident e ν‖ = Real.sqrt e * Real.exp x.re := by
  have he := h.1
  have hh := Real.sqrt_pos.mpr he
  rw [h.incident_eq,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),sqrt_recip,
    norm_exp,show ((x.re:ℂ) - I*x.im).re = x.re by simp]
  field_simp
  rw [Real.sq_sqrt he.le]

end Oscillator
end ReturnLaws
