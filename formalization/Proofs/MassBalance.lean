module

public import Statement
public import Proofs.MassModulation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact balance identities in the coordinate of Lemma 8.1 -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def mass (S : Shot s) (e d t : ℝ) := S.G e d * S.J (t/S.w e)
def rate (S : Shot s) (e d t : ℝ) := S.G e d / S.w e * S.integrand (t/S.w e)
def stock (S : Shot s) (e d t : ℝ) := S.W e d (S.D.X t)
def weightRatio (S : Shot s) (e d t : ℝ) :=
  S.modifier e t * S.coeffAlong e d (S.D.X t) / S.D.c
def loss (S : Shot s) (e d t : ℝ) := S.rate e d t * S.weightRatio e d t

namespace Stage
variable (h : S.Stage)
include h

theorem mass_deriv (d t : ℝ) : HasDerivAt (S.mass e d) (S.rate e d t) t := by
  have hm := ((h.J_deriv (t/S.w e)).comp t ((hasDerivAt_id' t).div_const (S.w e))).const_mul
    (S.G e d)
  convert hm using 1 <;> try rfl
  simp only [rate]
  ring

theorem mass_mono (he : 0 < e) (hG : 0 < S.G e d) : StrictMono (S.mass e d) :=
  fun _ _ hxy => mul_lt_mul_of_pos_left
    (h.J_mono (div_lt_div_of_pos_right hxy (S.w_pos he))) hG

theorem rate_eq (he : 0 < e) (d t : ℝ) :
    S.rate e d t = S.factor / e * (d*Real.exp (S.D.α*t^S.D.n/e))^S.D.p := by
  have hw := S.w_pos he
  rw [rate,G,integrand,div_pow,h.w_pow he,mul_pow,← Real.exp_nat_mul,factor,
    show (S.D.p:ℝ)*S.D.α*(t^S.D.n/e) = S.D.p*(S.D.α*t^S.D.n/e) by ring]
  field_simp

end Stage

namespace Sample
variable (h : S.Sample T e d C ξ)
include h

theorem parameter : 0 < S.G e d := h.stage.G_pos h.feedback h.eps h.height
theorem mass_pos (t) : 0 < S.mass e d t := mul_pos h.parameter (h.stage.J_pos _)
theorem rate_pos (t) : 0 < S.rate e d t :=
  mul_pos (div_pos h.parameter (S.w_pos h.eps)) (S.integrand_pos _)
theorem mono : StrictMono (S.mass e d) := h.stage.mass_mono h.eps h.parameter

theorem size_eq (ht : t ∈ Icc (-S.T₁) S.T₁) :
    S.M e d (S.D.X t)^S.D.p =
      e / (S.D.p*S.D.c) * (S.D.P.R S.D.n e t)^S.D.p * S.rate e d t := by
  have := h.eps
  have := h.feedback
  have := h.stage.p_cast
  rw [(h.ray.size ht h.height).2,h.stage.rate_eq h.eps,factor]
  simp only [mul_pow]
  field_simp

theorem stock_deriv (ht : t ∈ Icc (-S.T₁) S.T₁) (ha : S.Density e d (S.D.X t) C) :
    HasDerivAt (S.stock e d) (-S.loss e d t) t := by
  have hd := ha.gradient.slope.comp t
    ((h.stage.coord.1.at_point ht).differentiableAt (by simp)).hasDerivAt
  have := h.eps
  have := h.feedback
  have := h.stage.p_cast
  convert hd using 1 <;> try rfl
  rw [loss,weightRatio,modifier,h.size_eq ht]
  field_simp

end Sample

def deviation (S : Shot s) (C K : ℝ) := (K*C*K+K*S.D.c)/S.D.c
def overhead (S : Shot s) (C K : ℝ) := 1+S.deviation C K*(S.T₁+2)
def expense (S : Shot s) (C K : ℝ) := S.deviation C K*(2*K)

structure Balanced (S : Shot s) (e d t C K : ℝ) : Prop where
  span : t ∈ Icc (-S.T₁) S.T₁
  data : S.Density e d (S.D.X t) C
  mass : HasDerivAt (S.mass e d) (S.rate e d t) t
  stock : HasDerivAt (S.stock e d) (-S.loss e d t) t
  positive : 0 < S.loss e d t
  lower : S.rate e d t ≤ 2*K*S.loss e d t
  upper : S.loss e d t ≤ S.overhead C K*S.rate e d t
  error : |S.rate e d t - S.loss e d t| ≤
    S.expense C K*(|t|+e+S.m e d (S.D.X t))*S.loss e d t

structure Comparison (S : Shot s) (T e d C ξ K : ℝ) : Prop where
  sample : S.Sample T e d C ξ
  chart : S.Chart e K
  scale : S.Scale e d

namespace Comparison
variable (h : S.Comparison T e d C ξ K)
include h

theorem K_pos : 0 < K := zero_lt_one.trans_le h.chart.large
theorem C_pos : 0 < C := zero_lt_one.trans_le h.sample.large
theorem dev_pos : 0 < S.deviation C K :=
  div_pos (add_pos (mul_pos (mul_pos h.K_pos h.C_pos) h.K_pos)
    (mul_pos h.K_pos h.sample.feedback)) h.sample.feedback
theorem expense_pos : 0 < S.expense C K := mul_pos h.dev_pos (mul_pos two_pos h.K_pos)
theorem overhead_pos : 0 < S.overhead C K :=
  add_pos one_pos (mul_pos h.dev_pos (add_pos h.sample.stage.length two_pos))

theorem weight_low (ht : t ∈ Icc (-S.T₁) S.T₁) (ha : S.Density e d (S.D.X t) C) :
    1 ≤ 2*K*S.weightRatio e d t := by
  have hc := h.sample.feedback
  have hv := h.chart.pos _ ht
  have hi := (inv_le_iff_one_le_mul₀ hv).mp (h.chart.inv _ ht)
  rw [weightRatio,← mul_div_assoc,le_div_iff₀ hc]
  calc
    _ ≤ K*S.modifier e t*S.D.c := mul_le_mul_of_nonneg_right hi hc.le
    _ = 2*K*(S.modifier e t*(S.D.c/2)) := by ring
    _ ≤ _ := by have := h.K_pos; gcongr; exact ha.gradient.lower

theorem weight_error (ht : t ∈ Icc (-S.T₁) S.T₁) (ha : S.Density e d (S.D.X t) C) :
    |S.weightRatio e d t - 1| ≤ S.deviation C K*(|t|+e+S.m e d (S.D.X t)) := by
  let m := S.m e d (S.D.X t)
  let a := S.coeffAlong e d (S.D.X t)
  let v := S.modifier e t
  let q := |t|+e+m
  have hm : 0 < m := ha.amplitude.1
  have he := h.sample.eps
  have hc := h.sample.feedback
  have hv : 0 < v := h.chart.pos _ ht
  have hK := h.K_pos
  have hC := h.C_pos
  have hq : |t| ≤ q := by dsimp [q]; linarith
  have hq' : |S.D.X t - S.D.P.b|+e+m ≤ K*q := by
    dsimp [q]
    nlinarith [h.chart.base _ ht,h.chart.large]
  have ha' : |a-S.D.c| ≤ C*(K*q) :=
    ha.gradient.close.trans (mul_le_mul_of_nonneg_left hq' hC.le)
  have hv' : |v-1| ≤ K*q :=
    (h.chart.near _ ht).trans (mul_le_mul_of_nonneg_left hq hK.le)
  calc
    _ = |v*(a-S.D.c)+(v-1)*S.D.c| / S.D.c := by
      rw [← abs_of_pos hc,← abs_div]
      rw [abs_of_pos hc]
      change |v*a/S.D.c-1| = _
      congr 1
      field_simp
      ring
    _ ≤ (K*(C*(K*q)) + K*q*S.D.c)/S.D.c := by
      apply div_le_div_of_nonneg_right _ hc.le
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_pos hc]
      exact add_le_add (mul_le_mul (h.chart.bound _ ht) ha' (abs_nonneg _) hK.le)
        (mul_le_mul_of_nonneg_right hv' hc.le)
    _ = _ := by dsimp [q,m,deviation]; ring

theorem balance (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u) :
    S.Balanced e d t C K := by
  have hs := h.sample.stage
  have hy := hu.mem hs
  have hx : t ∈ Icc (-S.T₁) S.T₁ := ⟨ht.1,ht.2.trans hy.2⟩
  have ha := h.sample.density u hu _ ⟨(hs.span hx).1,hs.mono.monotoneOn hx hy ht.2⟩
  have hl := h.weight_low hx ha
  have hd := h.weight_error hx ha
  have hr := h.sample.rate_pos t
  have hk := h.K_pos
  have hp : 0 < S.loss e d t :=
    mul_pos hr (pos_of_mul_pos_right (one_pos.trans_le hl) (by positivity))
  have hb : S.rate e d t ≤ 2*K*S.loss e d t := by
    rw [loss,mul_left_comm]
    exact le_mul_of_one_le_right hr.le hl
  refine ⟨hx,ha,hs.mass_deriv _ _,h.sample.stock_deriv hx ha,hp,hb,?_,?_⟩
  · have hm : |t|+e+S.m e d (S.D.X t) ≤ S.T₁+2 := by
      linarith only [abs_le.mpr hx,h.scale.unit,ha.amplitude.2]
    have hv := hd.trans (mul_le_mul_of_nonneg_left hm h.dev_pos.le)
    rw [loss,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hr.le
    unfold overhead
    linarith only [(abs_le.mp hv).2]
  · have he := h.sample.eps
    have hm := ha.amplitude.1
    have hh := h.dev_pos
    calc
      _ = |S.weightRatio e d t - 1| * S.rate e d t := by
        rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,abs_sub_comm,loss]
        congr 1
        ring
      _ ≤ _ * (2*K*S.loss e d t) := mul_le_mul hd hb hr.le (by positivity)
      _ = _ := by unfold expense; ring

end Comparison
end Shot
end ReturnLaws
