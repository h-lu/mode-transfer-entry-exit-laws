module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A quantitative inverse on a closed ball and smoothness in parameters -/

open Metric

structure HalfMap (𝕜 : Type) [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (g : E → E) (a : E) (r : ℝ) : Prop where
  pos : 0 < r
  interior : MapsTo g (closedBall a r) (ball a r)
  diff : ∀ z ∈ closedBall a r, DifferentiableAt 𝕜 g z
  small : ∀ z ∈ closedBall a r, ‖fderiv 𝕜 g z‖ ≤ 1/2

namespace HalfMap
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] {g : E → E} {a x y : E} {r : ℝ}
    (h : HalfMap 𝕜 g a r)

section
include h

theorem contract (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) :
    ‖g x - g y‖ ≤ 1/2 * ‖x-y‖ :=
  (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le h.diff h.small hy hx

theorem error (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) (he : g y = y) :
    ‖x-y‖ ≤ 2*‖x-g x‖ := by
  have hh := h.contract hx hy
  rw [he] at hh
  linarith only [hh,norm_sub_le_norm_sub_add_norm_sub x (g x) y]

theorem unique (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) (he : g x = x)
    (he' : g y = y) : x = y := by
  have hh := h.error hx hy he'
  rw [he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem fixed [CompleteSpace E] : ∃ x ∈ closedBall a r, g x = x := by
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hk : k < 1 := by change (1/2:ℝ) < 1; norm_num
  have hm : MapsTo g (closedBall a r) (closedBall a r) := h.interior.mono_right ball_subset_closedBall
  have hl : LipschitzOnWith k g (closedBall a r) :=
    (convex_closedBall a r).lipschitzOnWith_of_nnNorm_fderiv_le h.diff h.small
  have hc : ContractingWith k (hm.restrict g _ _) :=
    ⟨hk,fun u v => hl u.property v.property⟩
  obtain ⟨y,hy,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc (mem_closedBall_self h.pos.le) (edist_ne_top _ _)
  exact ⟨y,hy,he⟩

end

omit [NormedSpace ℝ E] in
theorem invertible [CompleteSpace E] (T : E →L[𝕜] E) (ht : ‖T‖ ≤ 1/2) :
    (1-T).IsInvertible := by
  have hh := isUnit_one_sub_of_norm_lt_one (x := T) (by linarith)
  exact ⟨ContinuousLinearEquiv.ofUnit hh.unit,rfl⟩

end HalfMap

section
variable {𝕜 P E : Type} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {p : P} {x : E} {u : P → E} {G : P → E → E} {S : Set E}

/-- Smoothness of any branch characterized by local membership and uniqueness. -/
theorem implicit_smooth (h : ContDiffAt 𝕜 ∞ (Function.uncurry G) (p,u p))
    (hi : (fderiv 𝕜 (G p) (u p)).IsInvertible)
    (he : G p (u p) = 0) (hs : S ∈ 𝓝 (u p))
    (hu : ∀ᶠ q in 𝓝 p, ∀ y ∈ S, G q y = 0 → u q = y) :
    ContDiffAt 𝕜 ∞ u p := by
  have hd : HasFDerivAt (fun t : E => (p,t)) (ContinuousLinearMap.inr 𝕜 P E) (u p) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have heq : fderiv 𝕜 (G p) (u p) =
      (fderiv 𝕜 (Function.uncurry G) (p,u p)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp _ hd).fderiv
  rw [heq] at hi
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc := h.contDiffAt_implicitFunction hn hi
  apply hc.congr_of_eventuallyEq
  have hm : S ∈ 𝓝 (h.implicitFunction hn hi p) := by
    rw [show h.implicitFunction hn hi p = u p from h.implicitFunction_apply_self hn hi]
    exact hs
  filter_upwards [hu,h.eventually_apply_implicitFunction hn hi,hc.continuousAt.preimage_mem_nhds hm]
    with q hq hq' hqs
  exact hq _ hqs (hq'.trans he)

theorem HalfMap.smooth {a : E} {r : ℝ}
    (h : HalfMap 𝕜 (G p) a r) (hd : ContDiffAt 𝕜 ∞ (Function.uncurry G) (p,u p))
    (hx : u p ∈ closedBall a r) (he : G p (u p) = u p)
    (hu : ∀ᶠ q in 𝓝 p, ∀ y ∈ closedBall a r, G q y = y → u q = y) :
    ContDiffAt 𝕜 ∞ u p := by
  have hs := h.interior hx
  rw [he] at hs
  have h₀ : closedBall a r ∈ 𝓝 (u p) := mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall
  refine implicit_smooth (G := fun x y => y-G x y) (contDiffAt_snd.sub hd) ?_
    (sub_eq_zero.mpr he.symm) h₀ ?_
  · have heq : fderiv 𝕜 (fun y => y - G p y) (u p) = (1 - fderiv 𝕜 (G p) (u p)) :=
      ((hasFDerivAt_id (u p)).sub (h.diff _ hx).hasFDerivAt).fderiv
    rw [heq]
    exact invertible _ (h.small _ hx)
  · exact hu.mono fun _ hh y hy hy' => hh y hy (sub_eq_zero.mp hy').symm

end
end ReturnLaws
