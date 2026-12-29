module

public import Statement
public import Proofs.DuoSpectrum
public import Proofs.WindowShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform control of the residual scalar exponential on every subinterval -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def discrepancy (W : Window n) (f : ℝ → Op n) (η t : ℝ) :=
  W.traceCoeff f η t/2 + positiveRoot (W.Q f η) t - absc (f t)

theorem Cyclic.rate (h : W.Cyclic f t) :
    absc (f t) = W.traceCoeff f 0 t/2 + positiveRoot (W.Q f 0) t := by
  rw [Duo.pair_absc h.split,Duo.middle_absc,Duo.mid,Duo.rad_eq h.split,
    h.trace_zero,M_zero,positiveRoot,h.potential_zero]

theorem disc_bound {q : Param} (hK : 0 ≤ K) (hp : 0 ≤ q.2)
    (hc : W.Cyclic (F q.1) t)
    (hQ : ‖W.potential F q t - W.potential F (frozen q) t‖ ≤ K*|q.2|)
    (hA : ‖W.traceRate F q t - W.traceRate F (frozen q) t‖ ≤ K*|q.2|) :
    ‖W.discrepancy (F q.1) q.2 t‖ ≤ K*q.2/2 + barrier (W.potential F) K q t := by
  rw [Real.norm_eq_abs,abs_of_nonneg hp] at hQ hA
  have hs := barrier_le hK hp hQ
  rw [discrepancy,hc.rate,Real.norm_eq_abs]
  rw [show ∀ a b c d : ℝ, a/2+b-(c/2+d) = (a-c)/2+(b-d) from fun _ _ _ _ => by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hs)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right hA (by norm_num)

theorem area_bound {D J : ℝ → ℝ} (hab : a < b) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hc : ContinuousOn J (Icc a b)) (hn : ∀ t, 0 ≤ J t)
    (hJ : (∫ t in a..b, J t) ≤ M*η)
    (hd : ∀ t ∈ Icc a b, ‖D t‖ ≤ K*η/2 + J t) :
    OnPairs a b fun s t => |∫ x in s..t, D x| ≤ ((b-a)*K/2+M)*η := by
  intro s hs t ht
  let U := fun x => K*η/2 + J x
  have hu : ContinuousOn U (Icc a b) := continuousOn_const.add hc
  have hI : IntervalIntegrable J volume a b :=
    (hc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hv : IntervalIntegrable U volume a b :=
    (hu.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := U) ht.1 ?_
    (hu.mono (uIcc_subset_Icc hs ⟨hs.1.trans ht.1,ht.2⟩)).intervalIntegrable).trans ?_
  · exact Eventually.of_forall fun x hx => hd x ⟨hs.1.trans hx.1.le,hx.2.trans ht.2⟩
  refine (intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
    (Eventually.of_forall (fun x => add_nonneg (by positivity : 0 ≤ K*η/2) (hn x))) hv).trans ?_
  rw [show (∫ x in a..b, U x) = _ from intervalIntegral.integral_add
    (intervalIntegrable_const (c := K*η/2)) hI,intervalIntegral.integral_const,smul_eq_mul]
  linarith

namespace Family
variable (h : W.Family F)
include h

theorem cost : ∃ C > 0, ∀ᶠ q : Param in 𝓝 0, 0 < q.2 →
    OnPairs W.a W.b fun s t => |∫ x in s..t, W.discrepancy (F q.1) q.2 x| ≤ C*q.2 := by
  have hq := freeze_error (A := W.potential F) (a := W.a) (b := W.b)
    (fun _ hx => (h.coefficients hx).self_of_nhds.smooth)
  have ha := freeze_error (A := W.traceRate F) (a := W.a) (b := W.b)
    (fun _ hx => (h.coefficients hx).self_of_nhds.trace)
  obtain ⟨K,hK,hQ,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and (hq.and ha)).exists
  obtain ⟨M,hM,hm⟩ := h.barrier_integral K
  have hl := sub_pos.mpr h.span
  refine ⟨(W.b-W.a)*K/2+M,by positivity,?_⟩
  filter_upwards [h.reduction 3,hQ,hA,hm] with q hr hq ha hb hη
  rw [abs_of_pos hη] at hb
  exact area_bound h.span hK.le hη.le hb.1 (barrier_pos hK.le hη.le) hb.2
    (fun _ ht => disc_bound hK.le hη.le (hr.2 _ ht) (hq _ ht) (ha _ ht))

theorem H_bound : ∃ C > 0, ∀ᶠ q : Param in 𝓝 0, 0 < q.2 → |W.H (F q.1) q.2| ≤ C := by
  obtain ⟨C,hC,hp⟩ := h.cost
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with q hq he
  rw [Window.H,abs_div,abs_of_pos he,div_le_iff₀ he]
  exact hq he _ (left_mem_Icc.mpr h.span.le) _ (right_mem_Icc.mpr h.span.le)

end Family

end Window
end ReturnLaws
