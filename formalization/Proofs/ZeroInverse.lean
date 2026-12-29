module

public import Statement
public import Proofs.ZeroCoordinates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Complex inverse coordinates near the reference solution

The second complex variable is half the angular offset. The correction
to the reciprocal parameter is bounded on each fixed polydisk. -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
abbrev Parameter := ℂ × ℂ
variable {u v : Parameter} {d b c : ℂ}

def embed : ℂ →L[ℝ] Parameter := (ofRealCLM.comp reCLM).prod
  (ofRealCLM.comp ((1/2:ℝ) • imCLM))

def spanR (L : ℝ) := 4*L+4

def update (e ν : ℝ) (u : Parameter) (d : ℂ) :=
  (2*ν*u.2 - 2*u.1 - ((ν:ℂ)^2-4)*d +
    e*(u.2^2-4*d^2-2*u.1*d) - (1+e*d)*log (1+e*d))/8

theorem limit_bound (hL : 0 < L) (hu : u ∈ closedBall (0:Parameter) L) (d : ℂ) :
    ‖update 0 2 u d‖ < spanR L/2 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hu
  have heq : update 0 2 u d = (4*u.2-2*u.1)/8 := by
    norm_num [update]
  rw [heq,norm_div,show ‖(8:ℂ)‖ = 8 by norm_num]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 8)).trans_lt
  rw [norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold spanR; linarith only [hL,hu.1,hu.2]

theorem near_bound (hL : 0 < L) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (0,2), ∀ u ∈ closedBall (0:Parameter) L,
      ∀ d ∈ closedBall (0:ℂ) (2*spanR L),
        ‖update y.1 y.2 u d‖ < spanR L/2 ∧ ‖(y.1:ℂ)*d‖ < 1/2 := by
  let S := closedBall (0:Parameter) L ×ˢ closedBall (0:ℂ) (2*spanR L)
  let P := fun y : ℝ × ℝ => fun v : Parameter × ℂ =>
    ‖update y.1 y.2 v.1 v.2‖ < spanR L/2 ∧ ‖(y.1:ℂ)*v.2‖ < 1/2
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  suffices hh : ∀ᶠ y in 𝓝 ((0,2):ℝ × ℝ), ∀ v ∈ S, P y v by
    exact hh.mono fun y hy u hu d hd => hy (u,d) ⟨hu,hd⟩
  apply hs.eventually_forall_of_forall_eventually
  intro v hv
  let Z := (ℝ × ℝ) × (Parameter × ℂ)
  let Y : Z := ((0,2),v)
  have hd : ContinuousAt (fun z : Z => (z.1.1:ℂ)*z.2.2) Y := by fun_prop
  have hlog : ContinuousAt (fun z : Z => log (1+(z.1.1:ℂ)*z.2.2)) Y := by
    exact (Complex.contDiffAt_log (n := ∞) (x := 1+(Y.1.1:ℂ)*Y.2.2)
      (by left; simp [Y])).continuousAt.comp
      (f := fun z : Z => 1+(z.1.1:ℂ)*z.2.2) (continuousAt_const.add hd)
  have hc : ContinuousAt (fun z : Z => update z.1.1 z.1.2 z.2.1 z.2.2) Y := by
    unfold update; fun_prop
  exact (hc.norm.eventually (gt_mem_nhds (limit_bound hL hv.1 v.2))).and
    (hd.norm.eventually (gt_mem_nhds (by simp [Y])))

theorem embed_eq (x : ℂ) : embed x = ((x.re:ℂ),((x.im/2:ℝ):ℂ)) := by
  change ((x.re:ℂ),((1/2*x.im:ℝ):ℂ)) = _
  rw [one_div,inv_mul_eq_div]

theorem embed_norm (x : ℂ) : ‖embed x‖ ≤ ‖x‖ := by
  rw [embed_eq,Prod.norm_def,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  exact max_le (abs_re_le_norm x) ((div_le_self (abs_nonneg _) (by norm_num)).trans
    (abs_im_le_norm x))

theorem embed_le : ‖embed‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x; rw [one_mul]; exact embed_norm x

theorem real_part (ht : ‖(e:ℂ)*d‖ ≤ 1/2) : 0 < (1+e*d).re := by
  rw [add_re,one_re]
  linarith only [ht,neg_le_abs ((e:ℂ)*d).re,abs_re_le_norm ((e:ℂ)*d)]

theorem update_smooth (ν : ℝ) (u : Parameter) (ht : ‖(e:ℂ)*d‖ ≤ 1/2) :
    ContDiffAt ℂ ∞ (Function.uncurry (update e ν)) (u,d) := by
  have hl : ContDiffAt ℂ ∞ (fun z : Parameter × ℂ => log (1 + e*z.2)) (u,d) :=
    (Complex.contDiffAt_log (Or.inl (real_part ht))).comp (u,d)
      (f := fun z : Parameter × ℂ => 1+e*z.2) (by fun_prop)
  unfold Function.uncurry update
  fun_prop

structure Patch (e ν L : ℝ) : Prop where
  size : 0 < L
  bound : ∀ u ∈ closedBall (0:Parameter) L, ∀ d ∈ closedBall (0:ℂ) (2*spanR L),
    ‖update e ν u d‖ < spanR L/2 ∧ ‖(e:ℂ)*d‖ < 1/2

def shift (e ν L : ℝ) (u : Parameter) :=
  Classical.epsilon (fun d : ℂ => d ∈ closedBall 0 (spanR L) ∧ update e ν u d = d)

namespace Patch
variable (h : Patch e ν L)
include h

theorem pos : 0 < spanR L := by unfold spanR; linarith only [h.size]

theorem maps (hu : u ∈ closedBall (0:Parameter) L) :
    HalfMap ℂ (update e ν u) 0 (spanR L) := by
  have hr := h.pos
  have hd (x) (hx : x ∈ closedBall (0:ℂ) (2*spanR L)) : DifferentiableAt ℂ (update e ν u) x :=
    (((update_smooth ν u (h.bound u hu x hx).2.le).comp x
      (f := fun z => (u,z)) (by fun_prop)).differentiableAt (by simp))
  have hs : closedBall (0:ℂ) (spanR L) ⊆ closedBall 0 (2*spanR L) :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨hr,fun x hx => ?_,fun _ hx => hd _ (hs hx),?_⟩
  · rw [mem_ball,dist_zero_right]
    exact (h.bound u hu x (hs hx)).1.trans (by linarith)
  intro x hx
  have hi : closedBall x (spanR L) ⊆ closedBall (0:ℂ) (2*spanR L) :=
    closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hx])
  apply (Extension.derivative_le (g := update e ν u) (M := spanR L/2) hr (y := x)
    (fun _ ht => ⟨hd _ (hi ht),(h.bound u hu _ (hi ht)).1.le⟩)).trans
  rw [div_le_iff₀ hr]
  exact le_of_eq (by ring)

theorem chosen (hu : u ∈ closedBall (0:Parameter) L) :
    shift e ν L u ∈ closedBall 0 (spanR L) ∧ update e ν u (shift e ν L u) = shift e ν L u :=
  Classical.epsilon_spec ((h.maps hu).fixed)

theorem norm_shift (hu : u ∈ closedBall (0:Parameter) L) : ‖shift e ν L u‖ ≤ spanR L := by
  simpa only [mem_closedBall,dist_zero_right] using (h.chosen hu).1

theorem small (hu : u ∈ closedBall (0:Parameter) L) : ‖(e:ℂ)*shift e ν L u‖ ≤ 1/2 :=
  (h.bound u hu _ (closedBall_subset_closedBall (by linarith only [h.pos]) (h.chosen hu).1)).2.le

theorem smooth (hu : u ∈ ball (0:Parameter) L) : ContDiffAt ℂ ∞ (shift e ν L) u := by
  have hu' := ball_subset_closedBall hu
  refine (h.maps hu').smooth (update_smooth ν u (h.small hu')) (h.chosen hu').1 (h.chosen hu').2 ?_
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  intro y hy heq
  have hh := ball_subset_closedBall hv
  exact (h.maps hh).unique (h.chosen hh).1 hy (h.chosen hh).2 heq

end Patch
end Atlas
end Oscillator
end ReturnLaws
