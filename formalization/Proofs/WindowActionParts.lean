module

public import Statement
public import Proofs.WindowBranch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of both action components with the current phase and growth -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Turning

theorem action_control {J d : ℂ} (he : 0 < e)
    (hh : ‖J - d * (e:ℂ)‖ ≤ C * e^2) :
    |J.re/e - d.re| ≤ C*e ∧ |J.im/e - d.im| ≤ C*e := by
  have aux (x y : ℝ) (hx : |x-y*e| ≤ C*e^2) : |x/e-y| ≤ C*e := by
    rw [div_sub' he.ne',abs_div,abs_of_pos he,div_le_iff₀ he]
    convert hx using 1 <;> ring_nf
  constructor
  · apply aux
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using (Complex.abs_re_le_norm (J-d*e)).trans hh
  · apply aux
    simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add] using (Complex.abs_im_le_norm (J-d*e)).trans hh

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem action_current :
    ∀ᶠ e in 𝓝 0, (W.complexAction f e).im = W.phase f e ∧
      W.H f e = ((W.complexAction f e).re - (W.complexAction f 0).re)/e := by
  have ha := fixed_cont (a := W.a) (b := W.b) (A := W.halfTrace f) fun _ ht => h.half_smooth ht
  have hb := fixed_cont (a := W.a) (b := W.b) (A := W.Q f) fun _ ht => h.fixed_Q ht
  let U := fun e t => W.halfTrace f e t + positiveRoot (W.Q f e) t
  have hf : EqOn (fun t => absc (f t)) (U 0) (Icc W.a W.b) :=
    fun _ ht => (h.limit ht).rate
  have h0 := ha.self_of_nhds.add (root_cont hb.self_of_nhds)
  have hc : ContinuousOn (fun t => absc (f t)) (Icc W.a W.b) := h0.congr hf
  have hi : (∫ t in W.a..W.b, absc (f t)) = ∫ t in W.a..W.b, U 0 t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le h.span.le]; exact hf)
  filter_upwards [ha,hb] with e he hh
  have hu : ContinuousOn (U e) (Icc W.a W.b) := he.add (root_cont hh)
  have hd : W.H f e = ((∫ t in W.a..W.b, U e t) - (∫ t in W.a..W.b, U 0 t))/e := by
    rw [← hi,← intervalIntegral.integral_sub (hu.intervalIntegrable_of_Icc h.span.le)
      (hc.intervalIntegrable_of_Icc h.span.le)]
    rfl
  rw [hd,complexAction,action_parts h.span.le he hh,
    action_parts h.span.le ha.self_of_nhds hb.self_of_nhds]
  simp [phase,U]

theorem action_error :
    let d := ∫ t in W.a..W.b, W.firstVariation f t
    ∃ C > 0, Small fun e => |W.H f e - d.re| ≤ C*e ∧
      |W.phase f e/e - (W.phase f 0/e + d.im)| ≤ C*e := by
  obtain ⟨C,hC,hb⟩ := h.expansion
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,h.action_current.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e he hq hp
  have hu := action_control (show 0 < e from hp) he
  rw [Complex.sub_re,Complex.sub_im,hq.1,h.action_current.self_of_nhds.1,
    sub_div (W.phase f e),sub_sub] at hu
  rw [hq.2]
  exact hu

end Family

end Window
end ReturnLaws
