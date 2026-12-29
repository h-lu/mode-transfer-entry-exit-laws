module

public import Statement
public import Proofs.ZeroBoundary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform classification of the small-parameter strip -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

theorem direction (x c : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ s ≥ (0:ℝ), x = c + s • u := by
  by_cases he : x = c
  · exact ⟨1,norm_one,0,le_rfl,by simp [he]⟩
  exact ⟨NormedSpace.normalize (x-c),NormedSpace.norm_normalize (sub_ne_zero.mpr he),
    ‖x-c‖,norm_nonneg _,by rw [NormedSpace.norm_smul_normalize,add_sub_cancel]⟩

theorem to_zero {P : ℤ → ℂ} (hw : ∀ᶠ j in atTop, P j ∈ closedBall w 1) :
    Tendsto (fun j => (parameters j (P j)).1) atTop (𝓝[>] 0) := by
  intro S hS
  change ∀ᶠ j in atTop, (parameters j (P j)).1 ∈ S
  filter_upwards [hw,uniform_small w (Q := fun e => e ∈ S) hS] with j hj h
  exact h (P j) hj

theorem classify (hD : D.Analytic) (hg : Global D w δ)
    {J : ℤ} {P : ℤ → ℂ} {ρ : ℤ → ℂ → ℝ}
    (h : ∀ j ≥ J, dist (P j) w ≤ C*rate j ∧ D.Simple w j (P j) δ ∧
      D.Boundary w j (P j) δ (C*rate j) (ρ j)) :
    Small fun e => e < δ ∧ ∀ ν ∈ band,
      (∃ j x, Strip w x ∧ Coord j x e ν) ∧
      ∀ j x, Strip w x → Coord j x e ν →
        (D.Y e ν 4 1 = 0 ↔ J ≤ j ∧ x = P j) ∧
        (Inside (D.Y e ν) 1 (-3) 4 ↔ J ≤ j ∧
          ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ s ∈ Ico (0 : ℝ) (ρ j u), x = P j + s • u) := by
  filter_upwards [high hD w J,ScaleLimit.pos,ScaleLimit.id_zero.eventually_lt_const hg.pos]
    with e hh he he'
  refine ⟨he',?_⟩
  intro ν hv
  refine ⟨representative w he hv,?_⟩
  intro j x hx hq
  have hi (hJ : J ≤ j) := (h j hJ).2.1.2.2.2.2 x hx e ν hq he'
  constructor
  · constructor
    · intro hz
      have hJ := hh ν j x hx hq (Or.inl hz)
      exact ⟨hJ,(hi hJ).mp hz⟩
    · exact fun hz => (hi hz.1).mpr hz.2
  constructor
  · intro ha
    have hy := ((hg.test _ ⟨he,he'⟩ _ hv).inside.mp ha).le
    have hJ := hh ν j x hx hq (Or.inr hy)
    obtain ⟨u,hu,s,hs,rfl⟩ := direction x (P j)
    have hs' := ((h j hJ).2.2.2.2 u hu).2.2.2 s hs hx e ν hq he'
    exact ⟨hJ,u,hu,s,⟨hs,hs'.1.mp ha⟩,rfl⟩
  rintro ⟨hJ,u,hu,s,hs,rfl⟩
  exact (((h j hJ).2.2.2.2 u hu).2.2.2 s hs.1 hx e ν hq he').1.mpr hs.2

theorem sequence (hD : D.Analytic) (hw : D.Center w) :
    ∃ J : ℤ, 1 < J ∧ ∃ δ > 0, ∃ C > 0, ∃ P : ℤ → ℂ, ∃ ρ : ℤ → ℂ → ℝ,
      Global D w δ ∧ ∀ j ≥ J, dist (P j) w ≤ C*rate j ∧ D.Simple w j (P j) δ ∧
        D.Boundary w j (P j) δ (C*rate j) (ρ j) := by
  obtain ⟨δ,hg⟩ := global hD hw
  obtain ⟨K,hK,hf⟩ := families hD hw hg
  have hh : ∀ᶠ j : ℤ in atTop, ∃ c ρ, dist c w ≤ (50*K)*rate j ∧ D.Simple w j c δ ∧
      D.Boundary w j c δ ((50*K)*rate j) ρ := hf.mono fun j hj =>
    hj.solve (by rw [mul_assoc])
  obtain ⟨J,hj⟩ := eventually_atTop.mp (hh.and (eventually_gt_atTop (1:ℤ)))
  have hs := fun j h => (hj j h).1
  choose! P ρ hd using hs
  exact ⟨J,(hj J le_rfl).2,δ,hg.pos,50*K,by positivity,P,ρ,hg,hd⟩

theorem sequence_near {P : ℤ → ℂ} (h : ∀ᶠ j in atTop, dist (P j) w ≤ C*rate j)
    (hδ : 0 < δ) : ∀ᶠ j : ℤ in atTop, P j ∈ closedBall w δ := by
  filter_upwards [h,(rate_small.const_mul C).eventually_lt_const
    (by simpa : C*0 < δ)] with j hj he
  exact mem_closedBall.mpr (hj.trans he.le)

theorem zero_of_limits (hl : ∀ D : Oscillator, D.Analytic → D.Limits = Icc 3 4) : ZeroSpec := by
  intro D hD
  refine ⟨parameter_law hD.holomorphic,hl D hD,center hD,?_⟩
  intro w hw
  obtain ⟨J,hj,δ,hδ,C,hC,P,ρ,hg,hs⟩ := sequence hD hw
  have hn := sequence_near (P := P) (w := w) (C := C)
    ((eventually_ge_atTop J).mono (fun j hh => (hs j hh).1)) one_pos
  refine ⟨J,hj,δ,hδ,C,hC,P,ρ,?_,to_zero hn,classify hD hg hs⟩
  intro j h
  dsimp only
  rw [mul_div_assoc]
  exact hs j h

end Atlas
end Oscillator
end ReturnLaws
