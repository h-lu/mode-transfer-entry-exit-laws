module

public import Statement
public import Proofs.BranchIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Second-degree scaling of the real action and continuation on the slit plane -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem product_scale (d : Fin k → ℝ) (r t : ℝ) (z : ℂ) :
    product (line d (r*t)) (r*z) = (r:ℂ)^k * product (line d t) z := by
  have h (j : Fin k) : (r:ℂ)*z - line d (r*t) j = r*(z-line d t j) := by
    unfold line
    push_cast
    ring
  simp only [product,h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem positive_scale (hk : 0 < k) (d : Fin k → ℝ) (hr : 0 < r) (t : ℝ) :
    shift d (r^k : ℝ) (r*t) = (r:ℂ)*shift d 1 t := by
  obtain ⟨x,hx,he⟩ := above hk (line d t) zero_lt_one
  have ht := eq_above hk zero_lt_one hx he
  rw [Complex.ofReal_one] at ht
  unfold shift
  rw [ht,← Complex.ofReal_mul]
  apply eq_above hk (pow_pos hr k)
  · intro j
    rw [line,mul_assoc]
    exact mul_lt_mul_of_pos_left (hx j) hr
  rw [Complex.ofReal_mul,product_scale,he,Complex.ofReal_one,mul_one,Complex.ofReal_pow]

theorem action_scale (hk : 0 < k) (d : Fin k → ℝ) (ha : 0 < a) :
    action d a = (a:ℂ) ^ ((2/(k:ℝ):ℝ):ℂ) * action d 1 := by
  let r := a ^ (1/(k:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have he : r^k = a := by
    unfold r
    rw [one_div,Real.rpow_inv_natCast_pow ha.le hk.ne']
  have hs : a ^ (2/(k:ℝ)) = r^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast ha.le]
    congr 1
    push_cast
    ring
  have hi := integral_comp_mul_left_Ioi' (shift d (r^k : ℝ)) 0 hr
  rw [mul_zero] at hi
  simp_rw [positive_scale hk d hr] at hi
  rw [he] at hi
  rw [← Complex.ofReal_cpow ha.le,hs,Complex.ofReal_pow,action,← hi,integral_const_mul,
    Complex.real_smul,sq,mul_assoc]
  rfl

theorem Peak.continuation (hd : Peak d i) (hk : 3 ≤ k) (hg : g ∈ Complex.slitPlane) :
    action d g = g ^ ((2/(k:ℝ):ℝ):ℂ) * action d 1 := by
  let F (z : ℂ) := z ^ ((2/(k:ℝ):ℝ):ℂ) * action d 1
  have hf : DifferentiableOn ℂ F Complex.slitPlane :=
    (differentiableOn_id.cpow_const fun _ h => h).mul_const _
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using
      (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (1:ℝ)) (x := 1)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Complex.ofReal_ne_one.mpr (ne_of_gt hx))
  have he : ∃ᶠ z in 𝓝[≠] (1:ℂ), action d z = F z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact action_scale (by omega) d (zero_lt_one.trans hx)
  exact (hd.analytic hk).analyticOnNhd Complex.isOpen_slitPlane
    |>.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd Complex.isOpen_slitPlane)
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
      Complex.one_mem_slitPlane he hg

end Branch
end ReturnLaws
