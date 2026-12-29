module

public import Statement
public import Proofs.ZeroChart
public import Proofs.FrequencyGauge
public import Proofs.FrequencyExpansion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact phase formulas on the inverse chart -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}

theorem Coord.phase_eq (h : Coord j x e ν) (t : ℝ) :
    phase (Oscillator.z ν t)/e =
    (1/e)*(((t:ℂ)+1)^2/2-2) - I*(abscissa j x)*((t:ℂ)+1) - x.re - logScale e/2 := by
  have he := h.1
  rw [h.a_eq,h.2.2.1,logScale,phase,Oscillator.z]
  push_cast
  field_simp
  linear_combination ((ν:ℂ)^2 / e) * I_sq

theorem Coord.incident_eq (h : Coord j x e ν) :
    incident e ν = (Real.sqrt (1/e):ℂ) * exp (x.re - I*x.im) := by
  rw [incident,atten,neg_div,h.phase_eq,← sqrtP_real (one_div_pos.mpr h.1),sqrtP,
    ← ofReal_log (one_div_pos.mpr h.1).le,← exp_add]
  have hper (a : ℂ) : exp a = exp (a-j*(2*Real.pi*I)) := by
    rw [exp_sub,exp_int_mul_two_pi_mul_I,div_one]
  conv_rhs => rw [hper]
  rw [abscissa,logScale]
  push_cast
  congr 1
  ring

theorem sqrt_recip (e : ℝ) : Real.sqrt (1/e) = 1/Real.sqrt e := by
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one]

theorem Base.incident (h : Base j e ν) : Oscillator.incident e ν = 1/Real.sqrt e := by
  simp [h.coord.incident_eq]

theorem Base.raw (h : Base j e ν) : rawScale e ν = 2*Real.sqrt e := by
  have hh := Real.sqrt_pos.mpr h.pos
  rw [rawScale,h.incident,norm_div,norm_one,Complex.norm_of_nonneg hh.le]
  field_simp
  nlinarith [Real.sq_sqrt h.pos.le]


theorem norm_scaled (D : Oscillator) (he : 0 < e) (ν t : ℝ) :
    ‖D.scaled e ν t‖ = Real.exp ((5 + ν^2 - t^2)/(2*e)) * ‖D.Y e ν t‖ := by
  simp only [scaled,shifted,norm_smul,norm_exp,← mul_assoc,← Real.exp_add]
  congr 2
  simp [phase,Oscillator.z,sq,div_re,Complex.normSq_ofReal]
  field_simp
  ring

theorem half_exp (hp : 0 < p) : Real.exp (Real.log p / 2) = Real.sqrt p := by
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [sq,← Real.exp_add,add_halves,Real.exp_log hp,Real.sq_sqrt hp.le]

theorem Coord.norm (h : Coord j x e ν) (D : Oscillator) :
    ‖D.Y e ν 4‖ = Real.exp (7*(1/e)/2-x.re)/(1/e) * ‖D.rescaled j x‖ := by
  have he := h.1
  have hp := one_div_pos.mpr he
  have heq : 7*(1/e)/2-x.re+(5+ν^2-4^2)/(2*e) = Real.log (1/e)/2 := by
    rw [h.2.2.1]; field_simp; ring
  unfold rescaled
  rw [h.params]
  dsimp only
  rw [norm_smul,norm_scaled D he,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hf := congrArg Real.exp heq
  rw [Real.exp_add,half_exp hp] at hf
  have hg := congrArg (· * Real.sqrt (1/e)) hf
  rw [Real.mul_self_sqrt hp.le] at hg
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne']
  linear_combination -‖D.Y e ν 4‖ * hg

namespace Atlas
variable {u v : Parameter} {d b c : ℂ}

def offset (e : ℝ) (u : Parameter) (d : ℂ) :=
  -2*d - u.1 - log (1+e*d)/2

def twistAt (D : Oscillator) (e : ℝ) (u : Parameter) (d : ℂ) :=
  D.twist d u.2 (offset e u d)

def pulse (u : Parameter) := exp (u.1-2*I*u.2)

theorem pulse_embed (x : ℂ) : pulse (embed x) = exp (x.re - I*x.im) := by
  rw [pulse,embed_eq]; push_cast; congr 1; ring

theorem saddle_gauge (hf : update e ν u d = d) :
    2*(1+e*d)*gauge d u.2 (offset e u d) (I*ν) = -e*(u.2-ν*d)^2 := by
  rw [gauge,offset,mul_pow,I_sq]
  unfold update at hf
  linear_combination 8*hf - (2*ν*u.2*(1+e*d))*I_sq

theorem start_gauge (e : ℝ) (u : Parameter) (d : ℂ) :
    exp (-gauge d u.2 (offset e u d) (-2)) = sqrtP (1+e*d)*pulse u := by
  rw [gauge,offset,sqrtP,pulse,← exp_add]
  congr 1; ring

namespace Window
variable (h : Window j e ν L)
include h

theorem delta (hx : x ∈ closedBall (0:ℂ) L) :
    (move e ν L x : ℂ) = shift e ν L (embed x) :=
  h.patch.re_shift (embedded hx)

theorem ratio (hx : x ∈ closedBall (0:ℂ) L) :
    price j x = 1/e*(1+e*move e ν L x) := by
  have he := h.base.pos
  rw [h.price_eq hx]; field_simp

theorem root_ratio (hx : x ∈ closedBall (0:ℂ) L) :
    sqrtP (1+e*shift e ν L (embed x)) / Real.sqrt e = (Real.sqrt (price j x):ℂ) := by
  rw [← h.delta hx,h.ratio hx,Real.sqrt_mul (one_div_pos.mpr h.base.pos).le,
    sqrt_recip,← ofReal_mul,← ofReal_one,← ofReal_add,sqrtP_real (h.positive hx)]
  push_cast
  ring

theorem phase_delta (hx : x ∈ closedBall (0:ℂ) L) :
    phase (Oscillator.z (parameters j x).2 4)/(parameters j x).1 =
      phase (Oscillator.z ν 4)/e +
      gauge (shift e ν L (embed x)) (embed x).2 (offset e (embed x) (shift e ν L (embed x))) 5 := by
  have hl : logScale (parameters j x).1 = logScale e + Real.log (1+e*move e ν L x) := by
    change Real.log (price j x) = _
    rw [h.ratio hx,Real.log_mul (one_div_ne_zero h.base.pos.ne') (h.positive hx).ne']
    rfl
  have hp : (1:ℂ)/(parameters j x).1 = 1/e+shift e ν L (embed x) := by
    rw [← h.delta hx,← ofReal_one,← ofReal_div,← ofReal_div,← ofReal_add]
    exact congrArg ofReal (h.price_eq hx)
  rw [(h.coord hx).phase_eq,h.base.coord.phase_eq,hl,hp,gauge,offset,← h.delta hx,
    ← ofReal_mul,← ofReal_one,← ofReal_add 1 (e*move e ν L x),← ofReal_log (h.positive hx).le]
  simp only [embed_eq,abscissa,zero_im,zero_re]
  push_cast
  ring

end Window
end Atlas
end Oscillator
end ReturnLaws
