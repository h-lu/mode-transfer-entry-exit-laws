module

public import Statement
public import Proofs.ClockAverage

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The logarithmic amplitudes on the two sides of contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}
variable {P₀ : Timer s}

def logIn (S : Shot s) (e d x : ℝ) := Real.log (S.m e d x) - Real.log (S.M e d x)
def logOut (S : Shot s) (e d x : ℝ) :=
  logIn S e d x + S.D.P.S x / e + Real.log (S.δ*d)
def differenceRate (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  S.m e d x * G.coeff S e x (S.m e d x) - G.branch S x * G.coeff S 0 x (G.branch S x)

theorem log_link (hs : S.Stage) (e d : ℝ) :
    logOut S e d S.D.P.b = logIn S e d S.D.P.b + Real.log (S.δ*d) := by
  rw [logOut,hs.regular.value,zero_div,add_zero]

theorem log_out_coord (hs : S.Stage) (hr : S.Ray e C) (hd : 0 < d)
    (ht : t ∈ Icc (-S.T₁) S.T₁) (hR : 0 < S.D.P.R S.D.n e t) :
    logOut S e d (S.D.X t) =
      Real.log (S.m e d (S.D.X t)) - Real.log (S.D.P.R S.D.n e t) := by
  have hx : S.D.P.S (S.D.X t) = S.D.α*t^S.D.n := (hs.coord.2.2.2.2 t ht).2.2
  have hp := hs.pos
  rw [logOut,logIn,(hr.size ht hd).2,hx,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) hR.ne']
  ring

theorem Strip.cancel (h : G.Strip S r T) (hp : S.D.p = 1)
    (hx : x ∈ Icc S.D.P.b (S.D.X T)) :
    S.D.P.lam x = -(G.branch S x * G.coeff S 0 x (G.branch S x)) := by
  rcases hx.1.eq_or_lt with he|hl
  · subst x
    rw [h.stage.regular.stationary,branch_zero G S le_rfl,zero_mul,neg_zero]
  have hh := (h.column x hx).zero (h.positive x ⟨hl,hx.2⟩)
  rw [growth,hp,pow_one] at hh
  exact eq_neg_of_add_eq_zero_left hh

namespace Trace
variable (h : G.Trace S r H C ξ e d)
include h

theorem log_in_small (he : e ≤ 1/2) : |logIn S e d S.left| ≤ 2*e := by
  have hx := left_mem_Icc.mpr h.stage.left_le
  have hm := h.ray.positive h.stage h.input hx
  have hf := (le_add_of_nonneg_right (abs_nonneg _)).trans
    (h.cone.1.2.1.trans (h.negligible.trans (sq_le h.pos.le h.small)))
  have hp := ScaleLimit.log_near he hf
  have hy := (div_pos_iff_of_pos_right hm).mp hp.1
  rw [logIn,← Real.log_div hy.ne' hm.ne']
  exact hp.2

theorem log_in_deriv (hh : S.Hit e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    HasDerivAt (logIn S e d) (deriv (S.m e d) x / S.m e d x - S.D.P.linearRate e x/e) x := by
  have ha := ((h.regular (.inl hh) hx).differentiableAt one_ne_zero).hasDerivAt
  have hm := (h.bounded (.inl hh) hx).1
  have hu := h.M_pos (.inl hh) hx
  have hl := (h.lines x ⟨hx.1,hx.2.trans (h.stage.span (Ioc_subset_Icc_self hh.1)).2⟩).1
  apply ((ha.log hm.ne').sub ((M_deriv hl d).log hu.ne')).congr_deriv
  rw [← mul_assoc,mul_div_cancel_right₀ _ hu.ne']
  ring

theorem log_rate (hp : S.D.p = 1) (hh : S.Hit e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    |deriv (logIn S e d) x - S.m e d x*G.coeff S e x (S.m e d x)/e| ≤ e := by
  have hr := (h.tracks _ (.inl hh) _ hx).2.2.2.2.2.1
  have hm := (h.bounded (.inl hh) hx).1
  have he := h.pos
  rw [Graph.f,Graph.rate,ite_eq_right he.ne',hp,pow_one] at hr
  rw [(h.log_in_deriv hh hx).deriv]
  apply le_of_mul_le_mul_left _ (mul_pos he hm)
  rw [← abs_of_pos (mul_pos he hm),← abs_mul,abs_of_pos (mul_pos he hm)]
  have hb := mul_le_mul_of_nonneg_right h.negligible hm.le
  refine le_trans (le_of_eq ?_) (hr.trans ?_)
  · congr 1
    field_simp
    ring
  rw [mul_right_comm C]
  exact hb.trans_eq (by ring)


theorem log_in (hp : S.D.p = 1) (hh : S.Hit e d t) (ht : S.D.P.b ≤ S.D.X t)
    (hx : x ∈ Icc S.left S.D.P.b) :
    DifferentiableAt ℝ (logIn S e d) x ∧
      |deriv (logIn S e d) x - G.differenceRate S e d x / e| ≤ e := by
  have hi := Icc_subset_Icc_right ht hx
  rw [differenceRate,branch_zero G S hx.2,zero_mul,sub_zero]
  exact ⟨(h.log_in_deriv hh hi).differentiableAt,h.log_rate hp hh hi⟩

theorem log_out (hp : S.D.p = 1) (hc : G.Strip S r T) (hh : S.Hit e d t)
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc S.D.P.b (S.D.X t)) :
    DifferentiableAt ℝ (logOut S e d) x ∧
      |deriv (logOut S e d) x - G.differenceRate S e d x / e| ≤ e := by
  have hi := Icc_subset_Icc_left h.stage.left_mem.2.le hx
  have ho := h.stage.subset (Icc_subset_Icc h.stage.ordered (h.stage.span (hc.time ht)).2 hi)
  have hd := ((((h.log_in_deriv hh hi).differentiableAt.hasDerivAt).fun_add
    ((h.stage.regular.data ho).2.2.div_const e)).add_const (Real.log (S.δ*d)))
  refine ⟨hd.differentiableAt,?_⟩
  unfold logOut
  rw [hd.deriv,hc.cancel hp (Icc_subset_Icc_right (hc.coord ht).2 hx),neg_div,
    differenceRate,sub_div]
  convert h.log_rate hp hh hi using 2
  ring

end Trace
end Graph
end ReturnLaws
