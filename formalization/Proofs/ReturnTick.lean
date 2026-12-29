module

public import Statement
public import Proofs.ReturnAccumulate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform clock estimates at the current and displaced slow states -/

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

def tick (R : Plant K D γ ρ) (i : Vec q) (e t : ℝ) (w : Vec d) (y : Vec n) :=
  (R.φ (address D i t w y e)).1

theorem tick_eq (R : Plant K D γ ρ) (hi : i ∈ K) (ht : t ∈ Icc (D i).a (D i).v)
    (hw : w ∈ closedBall (D i).w₀ ρ) (hy : y ∈ closedBall (0 : Vec n) ρ) (he : e ∈ Icc 0 ρ) :
    R.tick i e t w y = (D i).k t w y e :=
  congrArg Prod.fst (R.agrees _ hi _ ht _ hw _ hy _ ⟨(neg_nonpos.mpr R.radius.le).trans he.1,he.2⟩)

theorem tick_frozen (R : Plant K D γ ρ) (hi : i ∈ K) (ht : t ∈ Icc (D i).a (D i).v) :
    R.tick i 0 t (D i).w₀ 0 = (D i).k₀ t :=
  R.tick_eq hi ht (mem_closedBall_self R.radius.le) (mem_closedBall_self R.radius.le)
    (left_mem_Icc.mpr R.radius.le)

theorem tick_cont (R : Plant K D γ ρ) (i : Vec q) (e : ℝ)
    (hw : ContinuousOn W (Icc a b)) (hy : ContinuousOn Y (Icc a b)) :
    ContinuousOn (fun t => R.tick i e t (W t) (Y t)) (Icc a b) :=
  R.smooth.continuous.fst.comp_continuousOn (f := fun t => address D i t (W t) (Y t) e)
    (continuousOn_const.prodMk (continuousOn_id.prodMk (hw.prodMk (hy.prodMk continuousOn_const))))

theorem k₀_cont (R : Plant K D γ ρ) (hi : i ∈ K) :
    ContinuousOn (D i).k₀ (Icc (D i).a (D i).v) :=
  (R.tick_cont i 0 continuousOn_const continuousOn_const).congr
    (fun _ ht => (R.tick_frozen hi ht).symm)

theorem Bounds.tick_gap (h : R.Bounds M) (i : Vec q) (e s t : ℝ) (w w' : Vec d) (y y' : Vec n) :
    |R.tick i e s w y - R.tick i e t w' y'| ≤ M * max |s-t| (max ‖w-w'‖ ‖y-y'‖) := by
  have hf := h.field (address D i s w y e) (address D i t w' y' e)
  rw [Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs,max_le_iff] at hf
  apply hf.1.trans_eq
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  simp [address,Prod.dist_eq,Real.dist_eq]

theorem Bounds.k₀_lip (h : R.Bounds M) (hi : i ∈ K) (hs : s ∈ Icc (D i).a (D i).v)
    (ht : t ∈ Icc (D i).a (D i).v) : |(D i).k₀ s-(D i).k₀ t| ≤ M*|s-t| := by
  rw [← R.tick_frozen hi hs,← R.tick_frozen hi ht]
  simpa only [sub_self,norm_zero,max_self,max_eq_left (abs_nonneg (s-t))] using
    h.tick_gap i 0 s t (D i).w₀ (D i).w₀ 0 0

theorem Bounds.state_gap (h : R.Bounds M) (i : Vec q) (e t : ℝ) (w w' : Vec d) (y : Vec n) :
    |R.tick i e t w y - R.tick i e t w' 0| ≤ M*max ‖w-w'‖ ‖y‖ := by
  simpa only [sub_self,abs_zero,sub_zero,max_eq_right
    (le_trans (norm_nonneg _) (le_max_left _ _) : 0 ≤ max ‖w-w'‖ ‖y‖)] using h.tick_gap i e t t w w' y 0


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

theorem Segment.tick {a b : ℝ} (h : R.Segment i e a b W Y) :
    ContinuousOn κₑ (Icc a b) := R.tick_cont i e h.slow_cont h.fast_cont

theorem tick_excess (R : Plant K D γ ρ) (i : Vec q) (e t : ℝ) (w : Vec d) (y : Vec n) :
    R.tick i e t w y - R.tick i e t w 0 = (R.values i e t w y).1 := rfl

theorem tick_motion (R : Plant K D γ ρ) (hi : i ∈ K)
    (h : (D i).Motion ρ δ e b W Y) : EqOn (fun t => R.tick i e t (W t) (Y t)) κ (Icc (D i).a b) :=
  fun _ ht => R.tick_eq hi (Icc_subset_Icc_right h.last.2 ht)
    (ball_subset_closedBall (h.tube _ ht).1) (ball_subset_closedBall (h.tube _ ht).2)
    (Ioc_subset_Icc_self h.eps)

theorem scalar_integral {f : ℝ → ℝ} (hh : ∀ t ∈ uIcc a b, |f t| ≤ C) :
    |∫ t in a..b, f t| ≤ C*|b-a| := by
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => by rw [Real.norm_eq_abs]; exact hh t (uIoc_subset_uIcc ht))
end Plant
end Passage
end ReturnLaws
