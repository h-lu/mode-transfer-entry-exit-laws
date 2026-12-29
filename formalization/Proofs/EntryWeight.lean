module

public import Statement
public import Proofs.GapUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform exponential bound for the nonlinear forcing after removing the action -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
namespace Gauge
open Layer
variable {F : H.Walk (Stop.reflect X H.r)} {f : ℝ → Vec n} {N : ℝ}

theorem Narrow.action (hr : H.Narrow r) (hi : i ∈ K) (ht : t ∈ (D i).early r) :
    let P := D i
    (t-P.a)*(P.lam P.a-2*H.μ) ≤ P.S t := by
  have hd : Icc (D i).a t ⊆ (D i).early r := Icc_subset_Icc_right ht.2
  have hy : Icc (D i).a t ⊆ Icc (D i).a (D i).v :=
    fun _ hz => (H.early_regular hi (Icc_subset_Icc_right (add_le_add_right hr.2.1 _)
      (hd hz))).1
  have hh := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (intervalIntegrable_const (c := (D i).lam (D i).a-2*H.μ))
    (((R.base.cont_lam hi).mono hy).intervalIntegrable_of_Icc ht.1)
    (fun _ hz => (hr.2.2 i hi _ (hd hz)).le)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hh

theorem Narrow.discount (hr : H.Narrow r) (hi : i ∈ K) (he : 0 < e)
    (ht : t ∈ (D i).early r) :
    let s := (t-(D i).a)/e
    Real.exp (-(D i).S t/e) * Real.exp (H.rate i*s) * Real.exp (H.rate i*s) ≤
      Real.exp (-H.μ*s) := by
  let s := (t-(D i).a)/e
  have hh := div_le_div_of_nonneg_right (hr.action hi ht) he.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) he.le
  have ha : ((D i).lam (D i).a-2*H.μ)*s ≤ (D i).S t/e := by
    apply le_trans _ hh
    exact le_of_eq (by unfold s; ring)
  dsimp only
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,neg_div]
  change -(_/e) + H.rate i*s + H.rate i*s ≤ -H.μ*s
  unfold rate
  linarith only [ha,mul_le_mul_of_nonneg_right (H.start hi).le hs,
    mul_nonneg H.damping.le hs]

namespace Walk.Agrees
variable (ha : F.Agrees i δ e l W Y)
include ha

theorem envelope (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Ioc 0 H.r) (ht : t ∈ (D i).early l) :
    let s := (t-(D i).a)/e
    ‖W t - (D i).star X δ e‖ ≤ H.r*Real.exp (H.rate i*s) ∧
      ‖Y t‖ ≤ H.r*Real.exp (H.rate i*s) := by
  let s := (t-(D i).a)/e
  have hs := (Short.invert he.1 ht).1
  have hp : |e| ≤ H.r := by rw [abs_of_pos he.1]; exact he.2
  have hw := ha.read he.1 ht
  dsimp only
  rw [hw.1,hw.2,F.selected_star hi hδ hx (Ioc_subset_Icc_self he)]
  refine ⟨(F.w_tail hi hδ hp hs).trans ?_,(F.decay hi hδ hp hs).trans
    (mul_le_mul_of_nonneg_right hδ.2.2.1.le (Real.exp_pos _).le)⟩
  rw [mul_div_assoc]
  have := H.Lpos
  have := H.Mpos
  have := H.damping
  have := hδ.1
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) (hp.trans H.small)).trans hδ.2.2.2.le)
    (Real.exp_pos _).le

theorem source (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (ht : t ∈ (D i).early l) :
    ‖weighted e (D i).S f t‖ ≤
      C*(2*H.r)*H.r * Real.exp (-H.μ*((t-(D i).a)/e)) := by
  have hw := ha.envelope hi hδ (hr.stop hx) he ht
  have hz := hf.bound _ (hl.regular (R.base.entry _ hi) ht).1
  have hp := hf.size
  have hu := H.radius
  have hb := hr.discount hi he.1 (Icc_subset_Icc_right (add_le_add_right (hl.length hx) _) ht)
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (hz.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hw.1 hw.2) hp.le) hw.2
      (norm_nonneg _) (by positivity))) (Real.exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*(2*H.r)*H.r))
  exact le_of_eq (by ring)

end Walk.Agrees

end Gauge
end Plant
end Passage
end ReturnLaws
