module

public import Statement
public import Proofs.ZeroSample

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Parameter estimates of all orders on each fixed disk -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}
variable {B₀ C₀ : Track}

def part (D : Oscillator) (j : ℤ) (i : Fin 2) (x : ℂ) := D.rescaled j x i

def remainder (D : Oscillator) (j : ℤ) (x : ℂ) :=
  D.rescaled j x 1 - D.aStar - D.bStar * exp (x.re-I*x.im)

def lead (D : Oscillator) (x : ℂ) := D.aStar + D.bStar * exp (x.re-I*x.im)

theorem part_eq (D : Oscillator) (j : ℤ) (x : ℂ) :
    part D j 1 x = lead D x + remainder D j x := by
  unfold part lead remainder; ring

theorem extensions (h : Uniform D j e ν C L) (hD : D.HolomorphicOnZone)
    (hR : 0 ≤ R) (hx : ‖x‖ + R < L) :
    Extension.Local embed x R (C*e) (part D j 0) ∧
    Extension.Local embed x R (C*(e*logScale e)) (remainder D j) := by
  obtain ⟨M,hM⟩ := hD.bound
  obtain ⟨B₀,C₀,ht⟩ := hM.slice.tracks
  have hx' : x ∈ ball (0:ℂ) L := by rw [mem_ball,dist_zero_right]; linarith
  have hs : closedBall (embed x) R ⊆ ball (0:Parameter) L :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith [embed_norm x])
  have hd (v : Parameter) (hv : v ∈ closedBall (embed x) R) (i : Fin 2) :
      ContDiffAt ℂ ∞ (fun y => output B₀ C₀ e ν L y i) v :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).contDiff.contDiffAt.comp v
      (h.1.patch.smooth_output B₀ C₀ (hs hv))
  constructor
  · refine ⟨fun y => output B₀ C₀ e ν L y 0,?_,fun v hv =>
      ⟨hd v hv 0,(h.2 _ _ ht v (ball_subset_closedBall (hs hv))).1⟩⟩
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    simp only [part,Function.comp_apply,h.1.output_eq ht hM.slice (ball_subset_closedBall hy)]
  refine ⟨fun y => output B₀ C₀ e ν L y 1 - prediction D y,?_,fun v hv =>
    ⟨?_,(h.2 _ _ ht v (ball_subset_closedBall (hs hv))).2⟩⟩
  · filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    simp only [remainder,Function.comp_apply,h.1.output_eq ht hM.slice (ball_subset_closedBall hy),
      prediction,pulse_embed,sub_add_eq_sub_sub]
  · exact (hd v hv 1).sub (show ContDiffAt ℂ ∞ (prediction D) v by
      unfold prediction pulse; fun_prop)

theorem cauchy {f : ℂ → ℂ} {m : ℕ} (hs : Extension.Local embed x (m:ℝ) C f)
    {i : ℕ} (hi : i ≤ m) : ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  simpa using Extension.Local.bound i embed_le (one_pos (α := ℝ))
    (hs.mono (by rw [mul_one]; exact_mod_cast hi))


theorem parameter_law (hD : D.HolomorphicOnZone) : D.ParameterLaw := by
  intro L hL m
  let R := L+(m:ℝ)+1
  obtain ⟨C,hc,h⟩ := plentiful hD (show 0 < R by unfold R; positivity)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨e,ν,ht⟩ := hj
  have hw := ht.1
  have hb := hw.base
  have hs : closedBall (0:ℂ) L ⊆ ball 0 R :=
    closedBall_subset_ball (by unfold R; linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨hb.index,⟨_,isOpen_ball,hs,fun _ hx => (hw.smooth hx).contDiffWithinAt⟩,
    ⟨_,isOpen_ball,hs,fun _ hx => (hw.rescaled_smooth hD hx).contDiffWithinAt⟩,?_⟩
  intro x hx
  have hq := hw.coord (ball_subset_closedBall (hs hx))
  refine ⟨hq,fun _ _ h' => h'.params,hq.norm D,?_⟩
  have hh := extensions ht hD (Nat.cast_nonneg m) (x := x)
    (by unfold R; rw [mem_closedBall,dist_zero_right] at hx; linarith)
  intro i hi
  constructor
  · refine (cauchy hh.1 hi).trans ?_
    have he := mul_le_mul_of_nonneg_left hb.e_bound hc.le
    have hj := hb.jpos
    rw [mul_one_div] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith only [hc]) hj.le)
  · refine (cauchy hh.2 hi).trans ?_
    have he := mul_le_mul hb.e_bound hb.log_bound hw.root.log_pos.le (one_div_pos.mpr hb.jpos).le
    exact (mul_le_mul_of_nonneg_left he hc.le).trans_eq (by ring)

end Atlas
end Oscillator
end ReturnLaws
