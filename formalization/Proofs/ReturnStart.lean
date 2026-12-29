module

public import Statement
public import Proofs.ReturnTracking
public import Proofs.TerminalContinue
public import Proofs.MatchingFamily
public import Proofs.LeadingRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The normalized amplitude at the matching section and the exponentially thin reference -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i

theorem small_square (hξ : 0 < ξ) (C : ℝ) :
    Small fun e => C * slack ξ e ≤ e^2 := by
  filter_upwards [ScaleLimit.exponential hξ C 2] with e he
  norm_cast at he
  exact he.le

theorem Admissible_start (h : P.Admissible γ) (hr : P.Rate e (γ/4))
    (he : 0 < e) (hz : z ≠ 0) (ha : |z| ≤ Real.exp ((γ/4)/e)) :
    P.wave δ e (costReal e z) P.u ≤ slack (γ/2) e := by
  have hb := h.budget h.u_mem
  rw [intervalIntegral.integral_same,add_zero] at hb
  have hc := (abs_le.mp (hr.action_close (h.entry.finish h.u_mem).1)).2
  rw [wave_start _ _ he hz]
  apply (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← add_div]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) he.le)

theorem EndBox.thin (h : R.EndBox i δ e χ c N)
    (hd : (D i).MixedData X δ e χ C ξ) (hn : N+1 ≤ M)
    (hu : C * slack ξ e ≤ e^2) (hv : 1 * slack ξ e ≤ e^2)
    (ht : t ∈ Icc (D i).u (D i).v) :
    ‖(Z₀).1 t-(D i).w₀‖ ≤ M*e ∧ ‖(Z₀).1 t-(D i).star X δ e‖ ≤ e^2 ∧ ‖(Z₀).2 t‖ ≤ e^2 := by
  rw [one_mul] at hv
  have hh := hd.2.2.2 t ht
  refine ⟨?_,hh.2.trans hu,((h.chosen.2.2.2.2 t ht).trans hh.1).trans hv⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (((D i).incoming δ e).w (D i).u) _).trans
  apply (add_le_add (h.mixed_bound ht) h.slow).trans
  linarith only [h.cost,mul_le_mul_of_nonneg_right hn h.step.le,h.step]

namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

theorem Recognized.connect {Z : R.Forward id} (h : Recognized Z i δ e)
    (hb : R.EndBox i δ e χ c N) (ha : (D i).amp δ e χ ≠ 0) :
    Z.slow i δ e (D i).u = (Z₀).1 (D i).u ∧
    Z.fast i δ e (D i).u - (Z₀).2 (D i).u =
      (D i).wave δ e (costReal e ((D i).amp δ e χ)) (D i).u • sgn ((D i).amp δ e χ) • (D i).r (D i).u := by
  have hu := right_mem_Icc.mpr hb.side.entry.au.le
  refine ⟨(h.2.2.2.2.1 hu).symm.trans hb.chosen.2.1.symm,?_⟩
  rw [← h.2.2.2.2.2 hu,hb.chosen.diff,wave_start _ _ hb.step ha,mul_smul,
    smul_comm |(D i).amp δ e χ|,smul_smul (sgn _),sgn_mul_abs]

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
