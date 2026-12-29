module

public import Statement
public import Proofs.HalfMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Canonical local fixed points for nonlinear maps vanishing at the base parameter -/

namespace HalfMap
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r s : ℝ} {g : F → F} {G : E → F → F} {a : E} {x y : F}

def center (g : F → F) := Classical.epsilon fun x =>
  ∃ r, HalfMap ℝ g 0 r ∧ x ∈ closedBall 0 r ∧ g x = x

omit [CompleteSpace F] in
theorem center_eq (h : HalfMap ℝ g 0 r) (hx : x ∈ closedBall 0 r) (he : g x = x) :
    center g = x := by
  have hm : ∃ s, HalfMap ℝ g 0 s ∧ center g ∈ closedBall 0 s ∧ g (center g) = center g :=
    Classical.epsilon_spec (p := fun z => ∃ s, HalfMap ℝ g 0 s ∧
      z ∈ closedBall 0 s ∧ g z = z) ⟨x,r,h,hx,he⟩
  obtain ⟨s,h',hy,he'⟩ := hm
  rcases le_total s r with hsr|hrs
  · exact h.unique (closedBall_subset_closedBall hsr hy) hx he' he
  · exact h'.unique hy (closedBall_subset_closedBall hrs hx) he' he

theorem center_spec (h : HalfMap ℝ g 0 r) :
    center g ∈ closedBall 0 r ∧ g (center g) = center g := by
  obtain ⟨x,hx,he⟩ := h.fixed
  rw [h.center_eq hx he]
  exact ⟨hx,he⟩

variable [CompleteSpace E]

theorem center_cd (h : ∀ᶠ q in 𝓝 a, HalfMap ℝ (G q) 0 r)
    (hd : ContDiffAt ℝ ∞ (Function.uncurry G) (a,center (G a))) :
    ContDiffAt ℝ ∞ (fun p => center (G p)) a :=
  h.self_of_nhds.smooth hd h.self_of_nhds.center_spec.1 h.self_of_nhds.center_spec.2
    (h.mono fun _ hq _ hx he => hq.center_eq hx he)

omit [CompleteSpace E] [CompleteSpace F] in
theorem local_contraction (hd : ContDiffAt ℝ ∞ (Function.uncurry G) (a,0))
    (hz : ∀ y, G a y = 0) :
    ∃ r > 0, ∀ᶠ q in 𝓝 a, HalfMap ℝ (G q) 0 r := by
  have hv : ContinuousAt (fun z : E × F => fderiv ℝ (G z.1) z.2) (a,0) := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply ContDiffAt.fderiv (n := ∞) (f := fun z : E × F => G z.1) _ contDiffAt_snd (by simp)
    exact hd.comp ((a,0),0) (f := fun z : (E × F) × F => (z.1.1,z.2)) (by fun_prop)
  have hb : ∀ᶠ z in 𝓝 (a,(0:F)),
      DifferentiableAt ℝ (G z.1) z.2 ∧ ‖fderiv ℝ (G z.1) z.2‖ ≤ 1/2 := by
    have hl : ‖fderiv ℝ (G a) 0‖ < 1/2 := by
      simp [show G a = fun _ => 0 from funext hz]
    filter_upwards [hv.norm.eventually (gt_mem_nhds hl),
      (hd.of_le (m := 1) (by simp)).eventually (by simp)] with z h₁ h₂
    exact ⟨(h₂.differentiableAt one_ne_zero).comp z.2
      (f := fun x => (z.1,x)) (by fun_prop),le_of_lt h₁⟩
  rw [nhds_prod_eq,eventually_prod_iff] at hb
  obtain ⟨_,hq,_,hr,hb⟩ := hb
  obtain ⟨r,hr,hx⟩ := nhds_basis_closedBall.eventually_iff.mp hr
  have hm : ContinuousAt (fun q => G q 0) a := hd.continuousAt.comp
    (f := fun q => (q,(0:F))) (by fun_prop)
  refine ⟨r,hr,?_⟩
  filter_upwards [hq,hm.norm.eventually (gt_mem_nhds
    (by rw [hz,norm_zero]; positivity : ‖G a 0‖ < r/2))] with q hq h₀
  have hi := fun x hx' => hb hq (hx (x := x) hx')
  refine ⟨hr,?_,fun _ hh => (hi _ hh).1,fun _ hh => (hi _ hh).2⟩
  intro x hy
  have ht := (convex_closedBall 0 r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := G q) (C := 1/2)
    (fun _ hh => (hi _ hh).1) (fun _ hh => (hi _ hh).2)
    (mem_closedBall_self hr.le) hy
  rw [mem_closedBall_zero_iff] at hy
  rw [sub_zero] at ht
  rw [mem_ball_zero_iff]
  linarith only [norm_le_norm_sub_add (G q x) (G q 0),ht,hy,show ‖G q 0‖ < r/2 from h₀]

end HalfMap
end ReturnLaws
