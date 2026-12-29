module

public import Statement
public import Proofs.WindowDyad

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth part of the endpoint dyad with frozen and current parameters -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem fix_x {A : E → ℝ → H} (hd : ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ContDiffAt ℝ ∞ (fun p => A p t) 0 := by
  have hf := hd.comp 0 (f := fun p : E => (p,t)) (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [Function.comp_def,Function.uncurry] using hf

omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
theorem point_bound {A : E → H} (hd : ContinuousAt A 0) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ p in 𝓝 0, ‖A p‖ ≤ C := by
  filter_upwards [eventually_gt_atTop ‖A 0‖] with C hC
  exact hd.norm.eventually (ge_mem_nhds hC)

theorem point_error {A : Param → H} (hd : ContDiffAt ℝ ∞ A 0) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ q in approach, ‖A q - A (frozen q)‖ ≤ M*q.2 := by
  have hf := freeze_error (a := 0) (b := 0) (A := fun p _ => A p)
    (fun t _ => hd.comp (0,t) (f := Prod.fst) contDiffAt_fst)
  filter_upwards [hf] with M hM
  filter_upwards [hM.filter_mono approach_le,step_pos] with q hq he
  simpa only [abs_of_pos he] using hq 0 (by simp)
end

namespace Family
variable (h : W.Family F)
include h

theorem positive_near (ht : t = W.a ∨ t = W.b) : ∀ᶠ q in 𝓝 0, 0 < W.potential F q t :=
  (h.cut_smooth (h.cut_mem ht)).continuousAt.eventually (lt_mem_nhds (h.cut_positive ht))

theorem link_smooth : ContDiffAt ℝ ∞ (fun q : Param => W.link (F q.1) q.2) 0 := by
  have ha := h.cut_mem (t := W.a) (.inl rfl)
  have hb := h.cut_mem (t := W.b) (.inr rfl)
  let S := fun q : Param => W.state (F q.1) q.2
  have hl := fix_x (A := S) (t := W.a) (h.coefficients ha).self_of_nhds.state_cd
  have hr := fix_x (A := S) (t := W.b) (h.coefficients hb).self_of_nhds.state_cd
  have hi := ((inversePair_iff.mp (h.coefficients hb).self_of_nhds.state_inv).contDiffAt_map_inverse
    (n := ∞)).comp 0 (f := fun q => S q W.b) hr
  have hu := (h.cut_smooth ha).sqrt (h.cut_positive (.inl rfl)).ne'
  have hv := (h.cut_smooth hb).sqrt (h.cut_positive (.inr rfl)).ne'
  have hz := hu.inv (Real.sqrt_pos_of_pos (h.cut_positive (.inl rfl))).ne'
  have hy : ContDiffAt ℝ ∞ (fun q => columnPair (W.potential F q) W.a W.b) 0 := by
    apply cd_outer
    · apply ContDiffAt.smul (contDiffAt_const (c := (1/2:ℝ)))
      apply ContDiffAt.add contDiffAt_const
      exact hz.smul contDiffAt_const
    exact contDiffAt_const.add (hv.smul contDiffAt_const)
  exact (hi.mul hy).mul hl

theorem link_freeze : ∀ᶠ M : ℝ in atTop, ∀ᶠ q in approach,
    ‖W.link (F q.1) q.2 - W.link (F q.1) 0‖ ≤ M*q.2 := by
  simpa only [frozen] using point_error h.link_smooth

theorem fixed_action : ∀ᶠ q in approach,
    W.link (F q.1) 0 (ray (F q.1) W.a) = ray (F q.1) W.b := by
  have ha := h.cut_mem (t := W.a) (.inl rfl)
  have hb := h.cut_mem (t := W.b) (.inr rfl)
  have ht := frozen_limit.mono_left approach_le
  filter_upwards [ht.eventually (h.reduction 3),ht.eventually h.sites,
    ht.eventually (h.positive_near (.inl rfl)),ht.eventually (h.positive_near (.inr rfl))]
    with q hc hs hl hr
  exact link_zero (hc.2 _ ha) (hc.2 _ hb) hl hr (hs _ hb).inv

end Family

end Window
end ReturnLaws
