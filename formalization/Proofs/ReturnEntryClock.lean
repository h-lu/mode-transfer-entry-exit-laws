module

public import Statement
public import Proofs.ReturnTick

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Entry layer clock through the matching section -/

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

local notation "κ" => (fun t => Passage.k (D i) t (W t) (Y t) e)
local notation "κₛ" => (fun t => Passage.k (D i) t (Passage.star (D i) X δ e) 0 e)
local notation "κ₀" => (Passage.k₀ (D i))
local notation "κ₁" => (Passage.k₁ (D i) δ)

local notation "κₑ" => (fun t => R.tick i e t (W t) (Y t))
local notation "κᵦ" => (fun t => R.tick i e t (W t) 0)
local notation "κᵣ" => (fun t => R.tick i e t (Passage.star (D i) X δ e) 0)

local notation "β₀" => (fun t => R.beam (α₀ t,σ*Ω t))
local notation "V₀" => (fun t => R.values i 0 t (Passage.w₀ (D i)) (β₀ t))
local notation "V₁" => (fun t => R.values i e t (W t) (Y t))

structure History (R : Plant K D γ ρ) (X : ℝ → ℝ) (i : Vec q) (M δ e : ℝ)
    (W : ℝ → Vec d) (Y : ℝ → Vec n) : Prop where
  mem : i ∈ K
  motion : (D i).Motion ρ δ e (D i).u W Y
  star : (D i).star X δ e ∈ closedBall (D i).w₀ ρ
  expansion : (D i).Expansion X δ e M
  early : |(∫ t in (D i).a..(D i).u, R.tick i e t (W t) (Y t) - R.tick i e t ((D i).star X δ e) 0)
    - e*(D i).Jin δ| ≤ (M+M*M)*e^2

namespace Gauge.Walk
variable {Z : R.Forward id} {l : ℝ}

local notation "W₀" => (Forward.slow Z i δ e)
local notation "Y₀" => (Forward.fast Z i δ e)

theorem Course.history (h : Course Z X i r M δ e χ) (hi : i ∈ K) (hf : R.Bounds M)
    (hs : (D i).Short X l) (ht : (D i).Through X δ e l C ξ) (hc : C ≤ M)
    (hξ : C*slack ξ e ≤ e^2) :
    R.History X i M δ e W₀ Y₀ := by
  let u := (D i).a+l
  let f (t : ℝ) := R.tick i e t (W₀ t) (Y₀ t) - κᵣ t
  let U := (D i).incoming δ e
  let g (t : ℝ) := (D i).k t (U.w t) (U.y t) e - (D i).k t ((D i).star X δ e) 0 e
  have he := h.expn.small.1
  have hp := hf.pos
  have hm := h.entry.1
  have h₁ := hs.start_mem.1
  have h₂ := hs.section_lt.le
  have heq : EqOn f g (Icc (D i).a (D i).u) := by
    intro t ht'
    dsimp only [f,g,U]
    rw [h.entry.2.2.2.2.1 ht',h.entry.2.2.2.2.2 ht']
    have hv := R.tick_motion hi hm ht'
    have hh := R.tick_eq hi (Icc_subset_Icc_right hm.last.2 ht') h.star
      (mem_closedBall_self R.radius.le) (Ioc_subset_Icc_self hm.eps)
    exact congrArg₂ (·-·) hv hh
  have h₀ : |(∫ t in (D i).a..u, f t) - e*(D i).Jin δ| ≤ M*e^2 := by
    have hh := ht.2.1
    change |(∫ t in (D i).a..u, g t)/e-(D i).Jin δ| ≤ C*e at hh
    rw [intervalIntegral.integral_congr (show EqOn f g (uIcc (D i).a u) from
      heq.mono (uIcc_subset_Icc (left_mem_Icc.mpr hm.last.1) (Ico_subset_Icc_self hs.start_mem))),
      show (∫ t in (D i).a..u, g t)-e*(D i).Jin δ = e*((∫ t in (D i).a..u, g t)/e-(D i).Jin δ) by
        rw [mul_sub,mul_div_cancel₀ _ he.ne'],abs_mul,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hc he.le)) he.le).trans_eq
      (by ring)
  have hmid (t) (hu : t ∈ Icc u (D i).u) : |f t| ≤ M*e^2 := by
    have hv := ht.2.2 t hu
    dsimp only at hv
    have hy := hv.trans hξ
    have hm' := Icc_subset_Icc_left h₁ hu
    rw [h.entry.2.2.2.2.1 hm',h.entry.2.2.2.2.2 hm'] at hy
    apply (hf.state_gap i e t (W₀ t) ((D i).star X δ e) (Y₀ t)).trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hv' := (le_add_of_nonneg_right (norm_nonneg _)).trans hy
    exact max_le ((le_add_of_nonneg_left (norm_nonneg _)).trans hv')
      ((le_add_of_nonneg_left (by positivity)).trans hy)
  have h₃ : |∫ t in u..(D i).u, f t| ≤ M*M*e^2 := by
    have hh := scalar_integral (f := f) (a := u) (b := (D i).u)
      (by rw [uIcc_of_le h₂]; exact hmid)
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at hh
    have hw := (sub_le_sub hm.last.2 h₁).trans h.expn.size
    exact hh.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))
  have hd : ContinuousOn f (Icc (D i).a (D i).u) :=
    (Z.segment i δ (D i).a (D i).u he).tick.sub (R.tick_cont i e continuousOn_const continuousOn_const)
  refine ⟨hi,hm,h.star,h.expn,?_⟩
  change |(∫ t in (D i).a..(D i).u, f t)-e*(D i).Jin δ| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hd.mono (Icc_subset_Icc_right h₂)).intervalIntegrable_of_Icc h₁)
    ((hd.mono (Icc_subset_Icc_left h₁)).intervalIntegrable_of_Icc h₂),add_sub_right_comm]
  exact (abs_add_le ..).trans ((add_le_add h₀ h₃).trans_eq (by ring))

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
