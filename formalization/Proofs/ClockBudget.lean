module

public import Statement
public import Proofs.ClockWindow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Bounding the integrated nonlinear power by the logarithmic mass drop -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem Density.log_stock (h : S.Density e d x C) :
    HasDerivAt (fun z => e * Real.log (S.W e d z))
      (-(S.D.p:ℝ) * S.m e d x ^ S.D.p * S.coeffAlong e d x) x := by
  have he := h.axes.line.pos
  have hm := h.amplitude.1
  have hM := h.size
  apply ((h.gradient.slope.log h.gradient.pos.ne').const_mul e).congr_deriv
  unfold W
  rw [div_pow]
  field_simp

theorem integral_by_primitive {g f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ∀ x ∈ Icc a b, ∃ y,
      HasDerivAt g y x ∧ y + C*f x ≤ 0) :
    C * (∫ x in a..b, f x) ≤ g a - g b := by
  have ha := left_mem_Icc.mpr hab
  have hh : AntitoneOn (fun x => g x + C * (∫ t in a..x, f t)) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨y,hy,hp⟩ := hg x hx
    exact ⟨_,hy.hasDerivWithinAt.add ((Volterra.primitive hf ha hx).const_mul _),hp⟩
  have ht := hh ha (right_mem_Icc.mpr hab) hab
  simp only [intervalIntegral.integral_same,mul_zero,add_zero] at ht
  linarith

def logCost (S : Shot s) (B A : ℝ) := |Real.log S.δ| + 1 + A + |S.D.α| * B^S.D.n
def powerCost (S : Shot s) (B A : ℝ) :=
  (|Real.log 2| + S.D.p*S.logCost B A)/(S.D.p*(S.D.c/2))

namespace Timing
variable (h : S.Timing T e d C ξ K L B A)
include h

theorem logCost_pos : 0 < S.logCost B A := by
  have := h.cut.pos
  have := h.pos
  unfold logCost
  positivity

theorem powerCost_pos : 0 < S.powerCost B A :=
  div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos h.stage.p_cast h.logCost_pos))
    (mul_pos h.stage.p_cast (half_pos h.feed))

theorem density (ht : S.Hit e d t) (hx : x ∈ Icc (S.cutPoint e d B) (S.D.X t)) :
    S.Density e d x C :=
  h.sample.density _ (.inl ht) x ⟨(h.split ht).1.trans hx.1,hx.2⟩

theorem m_cont (ht : S.Hit e d t) :
    ContinuousOn (S.m e d) (Icc (S.cutPoint e d B) (S.D.X t)) :=
  fun _ hx => (h.density ht hx).axes.m_deriv.continuousAt.continuousWithinAt

theorem power_log (ht : S.Hit e d t) :
    S.D.p*(S.D.c/2) * (∫ x in S.cutPoint e d B..S.D.X t, S.m e d x ^ S.D.p) ≤
      e*Real.log (S.W e d (S.cutPoint e d B)) - e*Real.log (S.W e d (S.D.X t)) := by
  apply integral_by_primitive (g := fun x => e * Real.log (S.W e d x)) (h.split ht).2
    ((h.m_cont ht).pow _)
  intro x hx
  have hv := h.density ht hx
  refine ⟨_,hv.log_stock,?_⟩
  have hh := mul_le_mul_of_nonneg_left hv.gradient.lower
    (mul_pos h.stage.p_cast (pow_pos hv.amplitude.1 S.D.p)).le
  rw [Pi.pow_apply]
  linarith only [hh]


theorem log_M (ht : S.Hit e d t) :
    -(e * Real.log (S.M e d (S.D.X t))) ≤ S.logCost B A * S.duration e d t^S.D.n := by
  have hi := Ioc_subset_Icc_self ht.1
  have he := h.eps
  obtain ⟨hR,_,ha⟩ := h.modulation _ hi
  have hp := h.stage.pos
  have hd := h.height
  have hs : -(S.D.α*t^S.D.n) ≤ |S.D.α| * (B*S.duration e d t)^S.D.n := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.time_le ht) _)
      (abs_nonneg _)
  rw [mul_pow] at hs
  have hv := h.eps_le t
  have hl := h.log_le t
  have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log S.δ)) he.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log d)) he.le
  have h₃ := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ha) he.le
  rw [(h.sample.ray.size hi hd).2,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) hR.ne',Real.log_mul hp.ne' hd.ne',
    mul_add,mul_div_cancel₀ _ he.ne',logCost]
  linarith only [h₁,h₂,h₃,hs,hl,mul_le_mul_of_nonneg_left hv (abs_nonneg (Real.log S.δ)),
    mul_le_mul_of_nonneg_left hv h.pos.le]

theorem log_exit (ht : S.Hit e d t) :
    -(e * Real.log (S.W e d (S.D.X t))) ≤
      (S.D.p:ℝ) * S.logCost B A * S.duration e d t^S.D.n := by
  have hd := h.density ht (right_mem_Icc.mpr (h.split ht).2)
  have hh := Real.log_nonpos hd.amplitude.1.le hd.amplitude.2
  rw [W,Real.log_pow,Real.log_div hd.size.ne' hd.amplitude.1.ne']
  linarith only [mul_le_mul_of_nonneg_left (h.log_M ht) h.stage.p_cast.le,
    mul_nonpos_of_nonneg_of_nonpos (mul_pos h.stage.p_cast h.eps).le hh]

theorem power (ht : S.Hit e d t) :
    (∫ x in S.cutPoint e d B..S.D.X t, S.m e d x ^ S.D.p) ≤
      S.powerCost B A * S.duration e d t^S.D.n := by
  have hw := h.toBand.stock_range (.inl ht) ⟨h.cut_mem.1,(h.toPrepared.early ht).le⟩
  have hb := (Real.log_le_log hw.1 hw.2).trans (le_abs_self _)
  have ha := mul_le_mul_of_nonneg_left hb h.eps.le
  change e * Real.log (S.W e d (S.cutPoint e d B)) ≤ _ at ha
  rw [powerCost,div_mul_eq_mul_div,le_div_iff₀ (mul_pos h.stage.p_cast (half_pos h.feed))]
  linarith only [h.power_log ht,ha,h.log_exit ht,
    mul_le_mul_of_nonneg_right (h.eps_le t) (abs_nonneg (Real.log 2))]

end Timing
end Shot
end ReturnLaws
