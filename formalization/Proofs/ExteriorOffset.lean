module

public import Statement
public import Proofs.ExteriorRoad

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact differential identities in the moving line and transverse space -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

def impulse (p : ℝ → Line n) (Y : ℝ → Vec n) (x : ℝ) :=
  -(deriv (left p) x (Y x) • (p x).r + amp p Y x • deriv (right p) x)

def force (K : ℝ) := 2*K + 2*K^2
theorem force_pos (hk : 0 < K) : 0 < force K := by unfold force; positivity

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem amp_bound (hx : x ∈ Icc a b) (Y : ℝ → Vec n) :
    |amp p Y x| ≤ K*‖Y x‖ := (p x).l.le_of_opNorm_le (h.dual x hx) _

theorem offset_bound (hx : x ∈ Icc a b) (Y : ℝ → Vec n) :
    ‖offset p Y x‖ ≤ (1+K)*‖Y x‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,h.line.norm hx,mul_one,add_mul,one_mul]
  exact add_le_add le_rfl (h.amp_bound hx Y)

theorem impulse_bound (hx : x ∈ Icc a b) (Y : ℝ → Vec n) :
    ‖impulse p Y x‖ ≤ force K * ‖Y x‖ := by
  have hk := h.pos
  have hd := mul_le_mul_of_nonneg_left (h.limit x hx).2 hk.le
  rw [impulse,norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,h.line.norm hx,mul_one]
  have hv := (deriv (left p) x).le_of_opNorm_le ((h.drow x hx).trans hd) (Y x)
  exact (add_le_add hv (mul_le_mul (h.amp_bound hx Y) ((h.dcol x hx).trans hd)
    (norm_nonneg _) (by positivity))).trans_eq (by unfold force; ring)

theorem stable_apply (hx : x ∈ Icc a b) {d : ℝ} (hd : 0 < d) (hg : g x = d • f x)
    (Y : ℝ → Vec n) :
    stable (g x) (offset p Y x) = d • ((f x - absc (f x) • 1) (Y x)) := by
  have hl := (h.line.2 _ hx).1
  have hu := h.line.unit hx
  have hc := projector_eq (leader_scale hl hd) (unit_scale hl hu hd)
  rw [hg]
  have hh : projector (d • f x) (offset p Y x) = 0 := by
    rw [hc,outer,ContinuousLinearMap.smulRight_apply,offset,map_sub,map_smul,hu.1.2.2,
      smul_eq_mul,mul_one,amp,sub_self,zero_smul]
  change (d • f x - projector (d • f x) - absc (d • f x) • (1:Op n)) (offset p Y x) = _
  rw [sub_apply,sub_apply,hh,sub_zero,absc_scale hl.dim _ hd]
  simp only [smul_apply,one_apply_eq_self,offset,map_sub,map_smul,hu.1.1,sub_apply]
  module

theorem offset_forced (hy : Runs f η a b Y) (he : 0 < η) (hh : ∀ x ∈ Icc a b, ‖Y x‖ ≤ N) :
    FastForced (stable ∘ g) a b η K 1 (offset p Y) (fun _ => force K*N) := by
  intro x hx
  obtain ⟨d,hd,hu,hg⟩ := h.time _ hx
  have hk := h.pos
  have hr : DifferentiableAt ℝ (right p) x := (h.line.smooth hx).1.differentiableAt (by simp)
  refine ⟨η*d,mul_pos he hd,mul_le_of_le_one_right he.le hu,impulse p Y x,?_,?_⟩
  · apply ((hy x hx).sub ((h.amp_deriv hy hx).smul hr.hasDerivAt.hasDerivWithinAt)).congr_deriv
    rw [Function.comp_apply,h.stable_apply hx hd hg,smul_smul,
      show 1/(η*d)*d = 1/η by field_simp]
    simp only [impulse,right,sub_eq_add_neg,add_comm]
  apply (h.impulse_bound hx Y).trans
  exact (mul_le_mul_of_nonneg_left (hh _ hx) (force_pos hk).le).trans
    (le_add_of_nonneg_left (by positivity))

theorem drift_error (hab : a < b) (hx : x ∈ Icc a b) (Y : ℝ → Vec n) :
    deriv (left p) x (Y x) - drift p x * amp p Y x =
      deriv (left p) x (offset p Y x) := by
  rw [offset,map_sub,map_smul,h.tangent hab hx,smul_eq_mul,mul_comm]

end Road

end Window
end ReturnLaws
