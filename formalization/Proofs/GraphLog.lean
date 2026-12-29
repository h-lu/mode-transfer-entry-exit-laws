module

public import Statement
public import Proofs.GraphError

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact cancellation of the two logarithmic rates -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov

namespace Meeting
variable (h : G.Meeting S e d x r K L H J)
include h

theorem quotient_pos (hM : 0 < S.M e d x) : 0 < quotientJ S e d x :=
  div_pos (mul_pos h.j (pow_pos hM _)) (pow_pos h.m _)

theorem log_identity (hM : 0 < S.M e d x) :
    e * deriv (fun t => Real.log (quotientJ S e d t)) x =
      S.D.P.dual e x (S.tangentSource e d x) / S.j e d x -
        ((S.D.p:ℝ)+1)*(S.D.P.dual e x (S.source e d x)/S.m e d x) := by
  have ha := h.station.axes
  have h₁ := ha.j_deriv
  have h₂ := M_deriv (S := S) ha.line d
  have h₃ := ha.m_deriv
  have he : (fun t => Real.log (quotientJ S e d t)) =ᶠ[𝓝 x]
      (fun t => Real.log (S.j e d t) + (S.D.p:ℝ)*Real.log (S.M e d t) -
        ((S.D.p:ℝ)+1)*Real.log (S.m e d t)) := by
    filter_upwards [h₁.continuousAt.eventually_ne h.j.ne',
      h₂.continuousAt.eventually_ne hM.ne',h₃.continuousAt.eventually_ne h.m.ne']
      with t h₁ h₂ h₃
    rw [quotientJ,Real.log_div (mul_ne_zero h₁ (pow_ne_zero _ h₂)) (pow_ne_zero _ h₃),
      Real.log_mul h₁ (pow_ne_zero _ h₂),Real.log_pow,Real.log_pow,Nat.cast_succ]
  have hd := ((h₁.log h.j.ne').fun_add ((h₂.log hM.ne').const_mul (S.D.p:ℝ))).fun_sub
    ((h₃.log h.m.ne').const_mul ((S.D.p:ℝ)+1))
  rw [he.deriv_eq,hd.deriv]
  have hj := h.j
  have hm := h.m
  have hp := h.pos
  field_simp
  ring

theorem m_source :
    S.D.P.dual e x (G.err S e d x)/S.m e d x =
      S.D.P.dual e x (S.source e d x)/S.m e d x -
        S.m e d x^S.D.p * G.coeff S e x (S.m e d x) := by
  have ha : S.D.P.dual e x (S.D.nonlin x e (G.onGraph S e d x)) =
      S.m e d x^(S.D.p+1)*G.coeff S e x (S.m e d x) := by
    rw [Graph.coeff,ite_eq_right h.m.ne',mul_div_cancel₀ _ (pow_ne_zero _ h.m.ne'),
      dual,ite_eq_right h.pos.ne']
    rfl
  rw [err,map_sub,ha,sub_div,pow_succ',mul_assoc,mul_div_cancel_left₀ _ h.m.ne']

theorem j_source :
    S.D.P.dual e x (G.err₁ S e d x)/S.j e d x =
      S.D.P.dual e x (S.tangentSource e d x)/S.j e d x -
        (((S.D.p:ℝ)+1)*S.m e d x^S.D.p * G.coeff S e x (S.m e d x) +
          G.h S e x (S.m e d x)) := by
  have ha := h.site.projected h.m h.in_ball
  rw [dual,ite_eq_right h.pos.ne'] at ha
  rw [err₁,map_sub,map_smul,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ h.j.ne',ha]

theorem log_eq (hM : 0 < S.M e d x) :
    e * deriv (fun t => Real.log (quotientJ S e d t)) x - G.h S e x (S.m e d x) =
      S.D.P.dual e x (G.err₁ S e d x)/S.j e d x -
        ((S.D.p:ℝ)+1)*(S.D.P.dual e x (G.err S e d x)/S.m e d x) := by
  rw [h.log_identity hM,h.j_source,h.m_source]
  ring

end Meeting
end Graph
end ReturnLaws

