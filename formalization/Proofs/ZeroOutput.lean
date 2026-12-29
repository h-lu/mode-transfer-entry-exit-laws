module

public import Statement
public import Proofs.ZeroPhase

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The normalized parameter family of terminal values -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}
variable {B₀ C₀ : Track}

def shape (e : ℝ) (u : Parameter) (d : ℂ) :=
  sqrtP (1+e*d)*exp (-gauge d u.2 (offset e u d) 5)

def output (B₀ C₀ : Track) (e ν L : ℝ) (u : Parameter) : Planes :=
  let d := shift e ν L u
  (shape e u d / Real.sqrt e * atten e (Oscillator.z ν 4)) •
    evolve B₀ C₀ (1/e+d) (1/e*ν+u.2) 5

theorem Patch.smooth_output (h : Patch e ν L) (B₀ C₀ : Track) (hu : u ∈ ball (0:Parameter) L) :
    ContDiffAt ℂ ∞ (output B₀ C₀ e ν L) u := by
  have hd := h.smooth hu
  have hp := real_part (h.small (ball_subset_closedBall hu))
  have hs : ContDiffAt ℂ ∞ (fun v => 1+(e:ℂ)*shift e ν L v) u :=
    contDiffAt_const.add (contDiffAt_const.mul hd)
  have hl := (Complex.contDiffAt_log (Or.inl hp) (n := ∞)).comp u hs
  have ht := (sqrtP_smooth hp).comp u hs
  have ha : ContDiffAt ℂ ∞ (fun v : Parameter => 1/(e:ℂ)*ν + v.2) u := by fun_prop
  have hh := evolve_smooth (contDiffAt_const (c := B₀)) (contDiffAt_const (c := C₀))
    ((contDiffAt_const (c := 1/(e:ℂ))).add hd) ha 5
  refine ContDiffAt.smul (f := fun v => shape e v (shift e ν L v) / Real.sqrt e *
    atten e (Oscillator.z ν 4)) ?_ hh
  unfold shape offset gauge
  simp only [Function.comp_def] at hl ht
  fun_prop

theorem Window.output_eq (h : Window j e ν L) (ht : tracks B₀ C₀ D) (hs : D.Slice M)
    (hx : x ∈ closedBall (0:ℂ) L) :
    output B₀ C₀ e ν L (embed x) = D.rescaled j x := by
  have hq := h.coord hx
  have hp : 1/(e:ℂ)+shift e ν L (embed x) = 1/((parameters j x).1:ℂ) := by
    rw [← h.delta hx,← ofReal_one,← ofReal_div,← ofReal_div,← ofReal_add]
    exact congrArg ofReal (h.price_eq hx).symm
  have ha : 1/(e:ℂ)*ν+(embed x).2 = 1/((parameters j x).1:ℂ)*(parameters j x).2 := by
    have hh := hq.a_eq
    rw [abscissa,← h.base.phase,mul_comm ν,mul_comm (parameters j x).2] at hh
    rw [embed_eq]
    simpa only [ofReal_add,ofReal_mul,ofReal_div,ofReal_one] using congrArg ofReal hh
  have hh := ht.unique (hs.onLine hq.1 (parameters j x).2)
    (show (5:ℝ) ∈ Icc (-2:ℝ) 5 by constructor <;> norm_num)
  rw [show (5:ℝ)-1 = 4 by norm_num] at hh
  unfold output rescaled
  dsimp only
  rw [hp,ha,hh,shape,mul_div_right_comm,h.root_ratio hx,atten,scaled,
    ← smul_assoc,Complex.real_smul,neg_div,neg_div,h.phase_delta hx,neg_add,exp_add]
  congr 1
  unfold price
  ring

theorem output_twist (ht : tracks B₀ C₀ D) (he : 0 < e)
    (hd : d = shift e ν L u) (hs : (twistAt D e u d).Slice M) :
    output B₀ C₀ e ν L u 0 =
      shape e u d / Real.sqrt e * (twistAt D e u d).scaled e ν 4 0 ∧
    output B₀ C₀ e ν L u 1 =
      sqrtP (1+e*d) / Real.sqrt e * (twistAt D e u d).scaled e ν 4 1 := by
  unfold twistAt at hs ⊢
  have hh := ht.twist_eq (ν := ν) hs he rfl rfl
  unfold output
  dsimp only
  rw [← hd,hh]
  simp only [PiLp.smul_apply,smul_eq_mul,pair_fst,pair_snd,shape,scaled,atten]
  constructor
  · ring
  rw [exp_neg]
  field_simp

def sample (D : Oscillator) (e ν : ℝ) (u : Parameter) (d : ℂ) :=
  let q := sqrtP (1+e*d)
  q * (D.α ν * exp (e*(u.2-ν*d)^2 / (2*(1+e*d))) + D.β ν * (q*pulse u))

def prediction (D : Oscillator) (u : Parameter) := D.aStar + D.bStar * pulse u

theorem sample_zero (D : Oscillator) (u : Parameter) (d : ℂ) :
    sample D 0 2 u d = prediction D u := by
  have hh : Oscillator.z 2 (-3) = -2-2*I := by unfold Oscillator.z; push_cast; ring
  simp [sample,sqrtP,prediction,α,β,hh,aStar,bStar,Gaussian.N,mul_comm I]

theorem Window.sample_eq (h : Window j e ν L) (D : Oscillator)
    (hu : u ∈ closedBall (0:Parameter) L) (hd : d = shift e ν L u) :
    sqrtP (1+e*d) / Real.sqrt e * (twistAt D e u d).P e ν = sample D e ν u d := by
  have hf : update e ν u d = d := hd.symm ▸ (h.patch.chosen hu).2
  have hn : 1+(e:ℂ)*d ≠ 0 := by
    rw [hd]
    exact ne_zero_of_re_pos (real_part (h.patch.small hu))
  have hg : -gauge d u.2 (offset e u d) (I*ν) =
      e*(u.2-ν*d)^2 / (2*(1+e*d)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hn)]
    linear_combination -(saddle_gauge hf)
  have hs : (e:ℂ) * incident e ν = (Real.sqrt e:ℂ) := by
    have he := Real.sqrt_pos.mpr h.base.pos
    rw [h.base.incident,mul_one_div,div_eq_iff (ofReal_ne_zero.mpr he.ne'),
      ← ofReal_mul,Real.mul_self_sqrt h.base.pos.le]
  rw [P,P₁_eq _ h.base.pos,P₂_eq,hs]
  unfold sample twistAt α β twist
  dsimp only
  rw [hg,start_gauge]
  have he := Real.sqrt_pos.mpr h.base.pos
  rw [← add_mul,div_mul_eq_mul_div,← mul_assoc,
    mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr he.ne')]
  ring

theorem Window.rescaled_smooth (h : Window j e ν L) (hD : D.HolomorphicOnZone)
    (hx : x ∈ ball (0:ℂ) L) : ContDiffAt ℝ ∞ (D.rescaled j) x := by
  obtain ⟨M,hm⟩ := hD.bound
  obtain ⟨B₀,C₀,ht⟩ := hm.slice.tracks
  have hh := ((h.patch.smooth_output B₀ C₀ (Window.emb hx)).restrict_scalars ℝ).comp x
    embed.contDiff.contDiffAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact (h.output_eq ht hm.slice (ball_subset_closedBall hy)).symm

theorem Window.output_error (h : Window j e ν L) (ht : tracks B₀ C₀ D)
    (hu : u ∈ closedBall (0:Parameter) L) (hd : d = shift e ν L u)
    (hs : (twistAt D e u d).JetBound M) (ha : (twistAt D e u d).Absolute e ν K)
    (hf : ‖shape e u d‖ ≤ C) (hr : ‖sqrtP (1+e*d)‖ ≤ C)
    (hg : ‖sample D e ν u d - prediction D u‖ ≤ C*(e*logScale e)) :
    ‖output B₀ C₀ e ν L u 0‖ ≤ (2*C*K+C)*e ∧
    ‖output B₀ C₀ e ν L u 1 - prediction D u‖ ≤ (2*C*K+C)*(e*logScale e) := by
  have he := h.base.pos
  have hl := h.root.log_pos
  have hh := h.root.root
  have hc := (norm_nonneg _).trans hf
  obtain ⟨h₁,h₂⟩ := output_twist ht he hd hs.slice
  obtain ⟨hu',hv'⟩ := ha 4 (by constructor <;> norm_num)
  rw [h.base.raw] at hu' hv'
  have aux {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ K*r*(2*Real.sqrt e)) :
      ‖a / Real.sqrt e * b‖ ≤ 2*C*K*r := by
    rw [norm_mul,norm_div,Complex.norm_of_nonneg hh.le,div_mul_eq_mul_div,div_le_iff₀ hh]
    exact (mul_le_mul ha hb (norm_nonneg _) hc).trans_eq (by ring)
  rw [h₁,h₂]
  constructor
  · exact (aux hf hu').trans (by rw [add_mul]; exact le_add_of_nonneg_right (by positivity))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sample D e ν u d) _).trans
  rw [← h.sample_eq D hu hd,← mul_sub,add_mul]
  rw [h.sample_eq D hu hd]
  exact add_le_add (aux hr hv') hg

end Atlas
end Oscillator
end ReturnLaws
