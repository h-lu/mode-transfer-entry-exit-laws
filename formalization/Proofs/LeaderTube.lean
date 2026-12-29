module

public import Statement
public import Proofs.LeaderChoice
public import Proofs.CompactLipschitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common gap and Lipschitz constants near compact families of simple leaders -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n : ℕ} {A B : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}
namespace Spectral
open Metric
variable {φ : Test n} {K : Set (Op n)} {C δ : ℝ}

theorem gap_uniform (hk : IsCompact K) (hg : ∀ A ∈ K, Good φ A 0) :
    Small fun γ => Small fun δ => ∀ A ∈ K, ∀ B ∈ ball A δ, Good φ B γ := by
  have hh : Small fun γ => Small fun δ => ∀ A ∈ K, ∀ B ∈ ball A δ, ∀ _ ∈ ball A δ,
      Good φ B γ := by
    refine compact_balls (P := fun γ B _ => Good φ B γ) hk ?_
    intro A ha
    obtain ⟨d,hd,hh⟩ := (hg _ ha).local_choice.2
    refine ⟨{B | Good φ B d},hh,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with γ hγ B hb _ _
    exact Good.mono hb (le_of_lt hγ)
  exact hh.mono fun _ h => h.mono fun _ hδ A ha B hb => hδ A ha B hb B hb

structure Tube (φ : Test n) (K : Set (Op n)) (δ γ C : ℝ) : Prop where
  rad : 0 < δ
  gap : 0 < γ
  pos : 1 ≤ C
  good : ∀ A ∈ K, ∀ B ∈ ball A δ, Good φ B γ
  bound : ∀ A ∈ K, ∀ B ∈ ball A δ, ‖choose φ B‖ ≤ C
  lip : ∀ A ∈ K, ∀ B ∈ ball A δ, ∀ D ∈ ball A δ,
    ‖choose φ B - choose φ D‖ ≤ C * ‖B-D‖
  absc : ∀ A ∈ K, ∀ B ∈ ball A δ, ∀ D ∈ ball A δ,
    |ReturnLaws.absc B - ReturnLaws.absc D| ≤ C * ‖B-D‖

theorem tube (hk : IsCompact K) (hg : ∀ A ∈ K, Good φ A 0) :
    ∃ γ > 0, ∀ᶠ C : ℝ in atTop, Small fun δ => Tube φ K δ γ C := by
  obtain ⟨γ,hg₀,hh⟩ := ((show Small (fun γ => 0 < γ) from self_mem_nhdsWithin).and (gap_uniform hk hg)).exists
  have hd (A) (ha : A ∈ K) : ContDiffAt ℝ ∞ (choose φ) A := (hg A ha).local_choice.1
  refine ⟨γ,hg₀,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),compact_sup hk (fun A ha => (hd A ha).continuousAt),
    compact_lipschitz hk (fun A ha => (hd A ha).of_le (by simp)),
    compact_lipschitz hk (fun A ha => (hg A ha).1.smooth.of_le (by simp))]
      with C hC h₀ h₁ h₂
  filter_upwards [self_mem_nhdsWithin,hh,h₀,h₁,h₂] with δ hd' hu h₀' h₁' h₂'
  exact ⟨hd',hg₀,hC,hu,h₀',h₁',by simpa only [Real.norm_eq_abs] using h₂'⟩

end Spectral
end ReturnLaws
