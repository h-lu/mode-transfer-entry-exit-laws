module

public import Statement
public import Proofs.WindowSmooth
public import Proofs.CompactLipschitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds in a compact strip, freezing only the small parameter -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {A : E → ℝ → H}

omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
theorem strip_sup (hd : ∀ t ∈ Icc a b, ContinuousAt (Function.uncurry A) (0,t)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ p in 𝓝 0, ∀ t ∈ Icc a b, ‖A p t‖ ≤ M := by
  have hc : IsCompact (({0} : Set E) ×ˢ Icc a b) := isCompact_singleton.prod isCompact_Icc
  filter_upwards [compact_sup (f := Function.uncurry A) hc (by
    rintro ⟨p,t⟩ ⟨(rfl : p = 0),ht⟩
    exact hd t ht)] with M hM
  obtain ⟨r,hr,hs⟩ := ((show Small fun r => 0 < r from self_mem_nhdsWithin).and hM).exists
  filter_upwards [ball_mem_nhds (0:E) hr] with p hp t ht
  exact hs (0,t) ⟨rfl,ht⟩ (p,t) (by simpa [mem_ball,Prod.dist_eq,hr] using hp)

omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
theorem strip_cont (hd : ∀ t ∈ Icc a b, ContinuousAt (Function.uncurry A) (0,t))
    (hδ : 0 < δ) : ∀ᶠ p in 𝓝 0, ∀ t ∈ Icc a b, ‖A p t - A 0 t‖ < δ := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hx := (hd t ht).comp (x := (0,t)) (f := fun z : E × ℝ => (0,z.2))
    (continuousAt_const.prodMk continuousAt_snd)
  exact ((hd t ht).sub hx).norm.eventually (gt_mem_nhds (by simpa using hδ))

theorem strip_lip (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ p in 𝓝 ((0:E),(0:E)), ∀ t ∈ Icc a b,
      ‖A p.1 t - A p.2 t‖ ≤ M * ‖p.1-p.2‖ := by
  have hc : IsCompact (({0} : Set E) ×ˢ Icc a b) := isCompact_singleton.prod isCompact_Icc
  filter_upwards [compact_lipschitz (f := Function.uncurry A) hc (by
    rintro ⟨p,t⟩ ⟨(rfl : p = 0),ht⟩
    exact (hd t ht).of_le (by simp))] with M hM
  obtain ⟨r,hr,hs⟩ := ((show Small fun r => 0 < r from self_mem_nhdsWithin).and hM).exists
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds (0:E) hr),
    continuousAt_snd.eventually (ball_mem_nhds (0:E) hr)] with p hp hq t ht
  have hu := hs (0,t) ⟨rfl,ht⟩ (p.1,t) (by simpa [mem_ball,Prod.dist_eq,hr] using hp)
    (p.2,t) (by simpa [mem_ball,Prod.dist_eq,hr] using hq)
  simpa only [Function.uncurry,← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    using hu
end

def frozen (p : Param) : Param := (p.1,0)
theorem frozen_cd : ContDiff ℝ ∞ frozen := contDiff_fst.prodMk contDiff_const
theorem frozen_limit : Tendsto frozen (𝓝 0) (𝓝 0) := frozen_cd.continuous.tendsto 0

theorem freeze_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : Param → ℝ → H}
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ p in 𝓝 (0:Param), ∀ t ∈ Icc a b,
      ‖A p t - A (frozen p) t‖ ≤ M * |p.2| := by
  filter_upwards [strip_lip hd] with M hM
  filter_upwards [(tendsto_id.prodMk_nhds frozen_limit).eventually hM] with p hp t ht
  simpa only [frozen,id_eq,← dist_eq_norm,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,
    max_eq_right (abs_nonneg p.2)] using hp t ht

end Window
end ReturnLaws
