module

public import Statement
public import Proofs.MotionRead
public import Proofs.MixedSandwich

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Compatibility of the prescribed signed rate with the terminal weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

theorem action_difference_bound (z x y u w η : ℝ)
    (hx : |x - y^2 * z| ≤ 1 * y^2) (hy : (1+|z|)*y^2 < η/2) (hw : |w-u| ≤ η/2) :
    |u+x-w| ≤ η := by
  have hh := abs_sub_abs_le_abs_sub x (y^2*z)
  rw [abs_mul,abs_of_nonneg (sq_nonneg y)] at hh
  have hm : |x| ≤ η/2 := by linarith only [hh,hx,hy]
  rw [abs_le] at hw hm ⊢
  constructor <;> linarith only [hw.1,hw.2,hm.1,hm.2]

theorem Chain.near_actions (hc : G.Chain m u₀ v₀) (ha : P.Aligned X δ G)
    (hp : P.Admissible γ) (hg : 0 < γ) (hb : EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v))
    (hr : ∀ η > 0, Small fun e => P.Rate e η) (ht : 0 < η) :
    Small fun e => |(P.signedRate G m).action e P.u - P.action e P.u| ≤ η := by
  obtain ⟨_,_,hu⟩ := hc.attached ha hg
  obtain ⟨hh,he⟩ := hc.short.fixed_margin
  obtain ⟨_,_,hs⟩ := hc.physical hh
  have hx := (hc.vanishing_space.pow 2).const_mul (1+|G.realGain m|)
  rw [zero_pow two_ne_zero,mul_zero] at hx
  filter_upwards [hu,hs 1 one_pos,hr _ (half_pos ht),
    hx.eventually (gt_mem_nhds (half_pos ht))] with e hu hs hr hx
  have h₀ := hu hp.entry hb
  have hi := hs _ _ he
  have hm : (P.signedRate G m).action e P.u = P.S P.u + P.cutShift (G.modeRate m e) :=
    split_action (P := P) (f := G.modeRate m e) (w := (P.signedRate G m).rate e) hp.entry hr hp.u_mem hi.1
      (fun _ hx => ite_eq_left hx) (fun _ _ hx => ite_eq_right hx)
  have hy : |P.cutShift (G.modeRate m e) - (chainScale k m e).α^2 * G.realGain m| ≤
      1 * (chainScale k m e).α^2 := by
    rw [h₀.cost_shift hp.entry]
    exact hi.2.1
  rw [hm]
  exact action_difference_bound _ _ _ _ _ _ hy hx (hr.action_close (hp.entry.finish hp.u_mem).1)

theorem Chain.mixed_transfer (hc : G.Chain m u₀ v₀) (ha : P.Aligned X δ G)
    (hp : P.Admissible γ) (hg : 0 < γ) (hb : EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v))
    (hr : ∀ η > 0, Small fun e => P.Rate e η) (ht : 0 < η)
    (hl : Small fun e => P.MixedData X δ e (χ-η) B N)
    (hu : Small fun e => P.MixedData X δ e (χ+η) C ξ) :
    Small fun e => (P.signedRate G m).MixedData X δ e χ C ξ ∧
      (P.signedRate G m).rawAmp δ χ e = P.rawAmp δ (χ-η) e := by
  filter_upwards [hc.near_actions ha hp hg hb hr ht,hl,hu,ScaleLimit.pos] with e hx hl hu he
  exact signed_mixed hp.uv.le he hx hl.1 hu

end Graded
end ReturnLaws
