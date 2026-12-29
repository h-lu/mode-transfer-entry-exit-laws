module

public import Statement
public import Proofs.TerminalLaunch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two-point error estimates with the vanishing zero section kept explicit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}

theorem translate_bound {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G}
    (hd : Differentiable ℝ g) (hl : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x-y‖)
    (x y z : E) : ‖(g (x+z) - g x) - (g (y+z) - g y)‖ ≤ L*‖z‖ * ‖x-y‖ := by
  let f := fun u => g (u+z) - g u
  have hf (u) : HasFDerivAt f (fderiv ℝ g (u+z) - fderiv ℝ g u) u := by
    have ht := (hd (u+z)).hasFDerivAt.comp u ((hasFDerivAt_id (𝕜 := ℝ) u).add_const z)
    rw [ContinuousLinearMap.comp_id] at ht
    exact ht.sub (hd u).hasFDerivAt
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun u _ => (hf u).differentiableAt) _ (mem_univ y) (mem_univ x)
  intro u _
  rw [(hf u).fderiv]
  simpa only [add_sub_cancel_left] using hl (u+z) u

structure Bounds (R : Plant K D γ ρ) (L : ℝ) : Prop where
  size : 1 ≤ L
  field : ∀ z u, ‖R.φ z - R.φ u‖ ≤ L * ‖z-u‖
  slope : ∀ z u, ‖fderiv ℝ R.φ z - fderiv ℝ R.φ u‖ ≤ L * ‖z-u‖
  jac : ∀ z u, ‖R.jacobian z - R.jacobian u‖ ≤ L * ‖z-u‖

theorem bounds (R : Plant K D γ ρ) : ∀ᶠ L in atTop, R.Bounds L := by
  obtain ⟨A,ha⟩ := ContDiff.lipschitzWith_of_hasCompactSupport R.compact R.smooth (by simp)
  have hc : ContDiff ℝ ∞ (fderiv ℝ R.φ) := R.smooth.fderiv_right (by simp)
  obtain ⟨B,hb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (R.compact.fderiv ℝ) hc (by simp)
  obtain ⟨C,hc'⟩ := R.jacobian_lip
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (A:ℝ),eventually_ge_atTop (B:ℝ),
    eventually_ge_atTop (C:ℝ)] with L hL hA hB hC
  refine ⟨hL,?_,?_,?_⟩
  all_goals intro z u; rw [← dist_eq_norm,← dist_eq_norm]
  · exact (ha.dist_le_mul z u).trans (mul_le_mul_of_nonneg_right hA dist_nonneg)
  · exact (hb.dist_le_mul z u).trans (mul_le_mul_of_nonneg_right hB dist_nonneg)
  exact (hc'.dist_le_mul z u).trans (mul_le_mul_of_nonneg_right hC dist_nonneg)

namespace Bounds
variable (h : R.Bounds L)
include h

theorem pos : 0 < L := one_pos.trans_le h.size

theorem by_state (i : Vec q) (e x : ℝ) (w : Vec d) (y y' : Vec n) :
    ‖R.values i e x w y - R.values i e x w y'‖ ≤ L*‖y-y'‖ := by
  unfold values excess
  rw [sub_sub_sub_cancel_right]
  refine (h.field _ _).trans_eq ?_
  rw [← dist_eq_norm,← dist_eq_norm]
  simp [input,Prod.dist_eq]

theorem small (i : Vec q) (e x : ℝ) (w : Vec d) (y : Vec n) :
    ‖R.values i e x w y‖ ≤ L*‖y‖ := by
  simpa only [values,excess,sub_self,sub_zero] using h.by_state i e x w y 0

theorem by_site (z u : Site q d) (y : Vec n) :
    ‖R.excess (z,y) - R.excess (u,y)‖ ≤ L*‖y‖*‖z-u‖ := by
  let v : Input q n d := (0,0,0,y,0)
  have ha (b : Site q d) : input b 0 + v = input b y := by
    simp [input,v,Prod.mk_add_mk]
  have hv : ‖v‖ = ‖y‖ := by simp [v,Prod.norm_def]
  have hd : ‖input z (0:Vec n) - input u 0‖ = ‖z-u‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    simp [input,Prod.dist_eq,max_assoc,max_left_comm,max_comm]
  have ht := translate_bound (R.smooth.differentiable (by simp)) h.slope (input z 0) (input u 0) v
  rw [ha,ha,hv,hd] at ht
  exact ht

theorem by_base (i : Vec q) (e x : ℝ) (w w' : Vec d) (y : Vec n) :
    ‖R.values i e x w y - R.values i e x w' y‖ ≤ L*‖y‖*‖w-w'‖ := by
  refine (h.by_site _ _ _).trans_eq ?_
  rw [← dist_eq_norm,← dist_eq_norm]
  simp [point,Prod.dist_eq]

theorem pair (i : Vec q) (e x : ℝ) (w w' : Vec d) (y y' : Vec n) :
    ‖R.values i e x w y - R.values i e x w' y'‖ ≤ L*‖y-y'‖ + L*‖y'‖*‖w-w'‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (R.values i e x w y') _).trans
    (add_le_add (h.by_state ..) (h.by_base ..))

end Bounds

end Plant
end Passage
end ReturnLaws
