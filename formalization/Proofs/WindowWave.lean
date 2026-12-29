module

public import Statement
public import Proofs.WindowCompact
public import Proofs.WindowConvert
public import Solution.Airy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform Airy comparison in the current family -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def approach := 𝓝[ {q : Param | 0 < q.2} ] (0:Param)
theorem approach_le : approach ≤ 𝓝 (0:Param) := nhdsWithin_le_nhds
theorem step_pos : ∀ᶠ q in approach, 0 < q.2 := self_mem_nhdsWithin
theorem step_limit : Tendsto Prod.snd approach (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.tendsto.mono_left approach_le,step_pos⟩
theorem step_small : ∀ᶠ q in approach, q.2 ≤ 1 :=
  (step_limit.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds zero_lt_one)

def boundRoot (η : ℝ) := η ^ (-1/6:ℝ)
theorem root_pos (hη : 0 < η) : 0 < boundRoot η := Real.rpow_pos_of_pos hη _
theorem root_one (hη : 0 < η) (he : η ≤ 1) : 1 ≤ boundRoot η := by
  simpa only [boundRoot,Real.one_rpow] using
    (Real.rpow_le_rpow_of_nonpos hη he (by norm_num : (-1/6:ℝ) ≤ 0))

theorem wt_bound (Q : ℝ → ℝ) (hη : 0 < η) (x : ℝ) :
    0 < Airy.weight Q η x ∧ Airy.weight Q η x ≤ boundRoot η := by
  have hp := Real.rpow_pos_of_pos hη (2/3:ℝ)
  refine ⟨by unfold Airy.weight; positivity,?_⟩
  rw [Airy.weight,boundRoot,show (-1/6:ℝ) = (2/3:ℝ)*(-1/4) by norm_num,
    Real.rpow_mul hη.le]
  exact Real.rpow_le_rpow_of_nonpos hp (le_add_of_nonneg_left (abs_nonneg _)) (by norm_num)

structure WaveBound (W : Window n) (f : ℝ → Op n) (η C : ℝ) : Prop where
  flow : OnPairs W.a W.b fun s t => ‖W.wave f η t s‖ ≤
    C * Airy.weight (W.Q f η) η t * Airy.weight (W.Q f η) η s
  last : ‖W.wave f η W.b W.a - Airy.bridge (W.Q f η) W.a W.b η‖ ≤ C*η

namespace Family
variable (h : W.Family F)
include h

theorem intervals : ∀ᶠ q in approach, W.Interval (F q.1) q.2 := by
  filter_upwards [step_pos,h.sites.filter_mono approach_le] with q he hs
  exact ⟨h.rank,he,hs⟩

theorem wave_bound : ∃ C > 0, ∀ᶠ q in approach, W.WaveBound (F q.1) q.2 C := by
  obtain ⟨𝒦,hK,hu⟩ := h.compact
  obtain ⟨C,hC,hp⟩ := twoTurns W.a W.b h.span 𝒦 hK
  refine ⟨C,hC,?_⟩
  filter_upwards [step_limit.eventually hp,hu.filter_mono approach_le] with q hq hQ
  exact ⟨(hq _ hQ).2.1,(hq _ hQ).2.2⟩

theorem states : ∀ᶠ C : ℝ in atTop, ∀ᶠ q in approach,
    ∀ x ∈ Icc W.a W.b, ‖W.state (F q.1) q.2 x‖ ≤ C ∧
      ‖(W.state (F q.1) q.2 x).inverse‖ ≤ C := by
  let T := fun q : Param => W.state (F q.1) q.2
  have h1 := strip_sup (A := T) (a := W.a) (b := W.b)
    (fun _ ht => (h.coefficients ht).self_of_nhds.state_cd.continuousAt)
  have h2 := strip_sup (A := fun q x => (T q x).inverse) (a := W.a) (b := W.b) (by
    intro t ht
    have hr := (h.coefficients ht).self_of_nhds
    exact (((inversePair_iff.mp hr.state_inv).contDiffAt_map_inverse (n := ∞)).comp
      (0,t) (f := Function.uncurry T) hr.state_cd).continuousAt)
  filter_upwards [h1,h2] with C hc hd
  filter_upwards [hc.filter_mono approach_le,hd.filter_mono approach_le] with q hm hn t ht
  exact ⟨hm t ht,hn t ht⟩

end Family

end Window
end ReturnLaws
