module

public import Statement
public import Proofs.PassageLaunch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A global quadratic error bound for the displaced comparison field -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}

def jacobian (R : Plant K D γ ρ) (z : Input q n d) :=
  fderiv ℝ (R.component z) z.2.2.2.1

theorem jacobian_cd (R : Plant K D γ ρ) : ContDiff ℝ ∞ R.jacobian :=
  R.component_cd.fderiv contDiff_snd.snd.snd.fst (by simp)

theorem jacobian_lip (R : Plant K D γ ρ) : ∃ M, LipschitzWith M R.jacobian := by
  have hc : HasCompactSupport R.jacobian := by
    apply HasCompactSupport.of_support_subset_isCompact (R.compact.fderiv ℝ)
    intro z hz
    refine subset_closure (show fderiv ℝ R.φ z ≠ 0 from ?_)
    intro h₀
    let k (y : Vec n) := (z.1,z.2.1,z.2.2.1,y,z.2.2.2.2)
    have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
    let y := z.2.2.2.1
    have hh := (((R.smooth.differentiable (by simp) z).hasFDerivAt.comp
      (f := k) y ((hk.differentiable (by simp) y).hasFDerivAt)).snd.snd).fderiv
    apply hz
    change fderiv ℝ (R.component z) y = 0
    apply hh.trans
    simp [h₀]
  exact ContDiff.lipschitzWith_of_hasCompactSupport hc R.jacobian_cd (by simp)

def Quadratic (R : Plant K D γ ρ) (C : ℝ) : Prop :=
  ∀ i x e w w' y, ‖(R.excess (point D i x e w,y)).2.2 -
    R.linear (address D i x w' 0 e) y‖ ≤ C*(‖w-w'‖+‖y‖)*‖y‖

theorem quadratic (R : Plant K D γ ρ) : ∃ C > 0, R.Quadratic C := by
  obtain ⟨M,hM⟩ := R.jacobian_lip
  refine ⟨M+1,by positivity,?_⟩
  intro i x e w w' y
  let z (w : Vec d) (v : Vec n) := address D i x w v e
  let B := R.linear (z w' 0)
  let f := R.component (z w 0)
  have hf : ContDiff ℝ ∞ f :=
    R.component_cd.comp (f := fun v => (z w 0,v)) (by fun_prop)
  have hd (v) : HasFDerivAt (fun v => f v - B v) (R.jacobian (z w v) - B) v :=
    ((hf.differentiable (by simp) v).hasFDerivAt).sub B.hasFDerivAt
  have hm (v) (hv : v ∈ closedBall (0:Vec n) ‖y‖) :
      ‖R.jacobian (z w v) - B‖ ≤ (M+1)*(‖w-w'‖+‖y‖) := by
    have hh := hM.dist_le_mul (z w v) (z w' 0)
    rw [dist_eq_norm] at hh
    apply hh.trans
    refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ dist_nonneg (by positivity)
    have hy : ‖v‖ ≤ ‖y‖ := by simpa using hv
    simp only [z,address,Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg _)]
    rw [dist_eq_norm]
    simp only [max_eq_right (le_trans (norm_nonneg _) (le_max_left _ _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (hy.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hh := (convex_closedBall (0:Vec n) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun v _ => (hd v).differentiableAt) (fun v hv => by rw [(hd v).fderiv]; exact hm v hv)
    (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall (0:Vec n) ‖y‖ by simp)
  change ‖f y - f 0 - B y‖ ≤ _
  rw [sub_right_comm]
  simpa only [map_zero,sub_zero] using hh

end Plant

structure Forced (P : Passage n d m) (X : ℝ → ℝ) (δ e C : ℝ)
    (W : ℝ → Vec d) (Y f : ℝ → Vec n) : Prop where
  size : 0 < C
  pos : 0 < e
  driven : Driven (P.A X δ e) e P.a P.v Y f
  slow : ∀ x, ∃ v, HasDerivAt W v x ∧ ‖v‖ ≤ C*‖Y x‖
  bound : ∀ x ∈ Icc P.a P.v,
    ‖f x‖ ≤ C*(‖W x - P.star X δ e‖+‖Y x‖)*‖Y x‖

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
namespace Forward
variable (Z : R.Forward id)

def noise (X : ℝ → ℝ) (i : Vec q) (δ e x : ℝ) :=
  (R.excess (Z.data i δ e x)).2.2 - (D i).A X δ e x (Z.fast i δ e x)

theorem driven (hi : i ∈ K) (he : e ∈ Ioc 0 ρ)
    (hw : (D i).star X δ e ∈ closedBall (D i).w₀ ρ) :
    Driven ((D i).A X δ e) e (D i).a (D i).v (Z.fast i δ e) (Z.noise X i δ e) := by
  have hc := R.lin_cont hi hw (show e ∈ Icc (-ρ) ρ from
    ⟨(neg_nonpos.mpr R.radius.le).trans he.1.le,he.2⟩)
  have h₀ := R.excess_cd.continuous.comp (Z.data_cont i δ he.1)
  refine ⟨hc,h₀.snd.snd.continuousOn.sub
    (hc.clm_apply (Z.line_cont i δ he.1).snd.continuousOn),?_⟩
  intro x _
  rw [noise,add_sub_cancel]
  exact Z.fast_deriv i δ he.1 x

theorem forced (F : H.Walk (Stop.reflect X H.r)) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X H.r) (he : e ∈ Ioc 0 H.r) (hC : R.Quadratic C) :
    (D i).Forced X δ e (max C H.L) (Z.slow i δ e) (Z.fast i δ e) (Z.noise X i δ e) := by
  have he' : e ∈ Ioc 0 ρ := ⟨he.1,he.2.trans H.sub⟩
  have hw : (D i).star X δ e ∈ closedBall (D i).w₀ ρ := by
    rw [F.selected_star hi hδ hx (Ioc_subset_Icc_self he)]
    exact F.terminal_near hi hδ (by rw [abs_of_pos he.1]; exact he.2)
  refine ⟨lt_max_of_lt_right H.Lpos,he.1,Z.driven hi he' hw,?_,?_⟩
  · intro x
    refine ⟨_,Z.slow_deriv i δ he.1 x,?_⟩
    have hb := (norm_fst_le (R.excess (Z.data i δ e x)).2).trans
      ((norm_snd_le _).trans (H.excess_le _))
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro x ht
  rw [noise,A,R.linear_eq hi ht hw
    ⟨(neg_nonpos.mpr R.radius.le).trans he.1.le,he'.2⟩]
  exact (hC i x e (Z.slow i δ e x) _ (Z.fast i δ e x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (norm_nonneg _))

end Forward
end Plant
end Passage
end ReturnLaws
