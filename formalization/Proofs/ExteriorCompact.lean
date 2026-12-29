module

public import Statement
public import Proofs.ExteriorLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A common regular-piece estimate for every admissible physical section -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

namespace Powers
variable (hp : G.Powers k m J a b)
include hp

open Window
open scoped Real

theorem angular_compact (hw : Arrangement (G.modelLimit k m J) ws) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ r in 𝓝 (0:ℝ), ∀ t, Outside ws t → G.c+r^m*t ∈ Icc a b →
      Point (G.angular k m J) (sweep m G.c r t) K := by
  let P := fun u : ℝ × ℝ => fun z : ℝ × ℝ => compatible m G.c (u.2,z) →
    Point (G.angular k m J) (u.2,z) u.1
  have hc : ∀ᶠ u in (atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ), ∀ z ∈ angles ws a b, P u z := by
    apply compact_filter (P := P) (compact_angles ws a b)
    rintro ⟨y,x⟩ hy
    have ht : Tendsto (fun u : (ℝ × ℝ) × ℝ × ℝ => (u.1.2,u.2))
        (((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) ×ˢ 𝓝 (y,x)) (𝓝 (0,y,x)) :=
      (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
    by_cases he : compatible m G.c (0,y,x)
    · obtain ⟨M,hm⟩ := point_near (hp.short.angular_smooth hy.1.2 0 y m J)
        (hp.angular_leader hw hy he)
      have hu : Tendsto (fun u : (ℝ × ℝ) × ℝ × ℝ => u.1.1)
          (((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) ×ˢ 𝓝 (y,x)) atTop := tendsto_fst.comp tendsto_fst
      filter_upwards [ht.eventually hm,hu.eventually (eventually_ge_atTop M)] with u hv hx _
      exact hv.mono hx
    filter_upwards [ht.eventually (incompatible_near he)] with u hu hz
    exact (hu hz).elim
  filter_upwards [hc.curry] with K hK
  filter_upwards [hK] with r hr t ht hx
  exact hr _ (angle_mem ht hx) (sweep_compatible m G.c r t)

theorem plain (hw : Arrangement (G.modelLimit k m J) ws) (hδ : 0 < δ) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ s t, δ ≤ t-s →
      (∀ x ∈ Icc s t, Outside ws x ∧ G.c+r^m*x ∈ Icc a b) →
      Plain (G.current k m J r) (powered k m r).η s t C := by
  obtain ⟨K,hK,hL,hD,hp'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (π+(b-a))).and ((eventually_ge_atTop (1/δ)).and
      (hp.angular_compact hw)))).exists
  filter_upwards [plain_uniform (n := g) K] with C hc
  filter_upwards [ScaleLimit.pos,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    hp'.filter_mono nhdsWithin_le_nhds,hp.eta_limit.eventually hc] with r hr hu hs he s t hst hi
  have hl := ((div_le_iff₀ hδ).mp hD).trans
    (mul_le_mul_of_nonneg_left hst (zero_le_one.trans hK))
  exact he _ _ _ (hp.stretch hr hu hK hL (sub_pos.mp (hδ.trans_le hst)) hl
    (fun _ hx => (hi _ hx).2) (fun _ hx => hs _ (hi _ hx).1 (hi _ hx).2))

end Powers

end Graded
end ReturnLaws
