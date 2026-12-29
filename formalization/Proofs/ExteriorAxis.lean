module

public import Statement
public import Proofs.ExteriorScale
public import Proofs.LeaderTests
public import Proofs.WindowFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The two axis readings at an extreme simple eigenvalue -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {i₀ : Fin n}

def Mark (i : Fin n) (A : Op n) : Prop :=
  Leader A (absc A) 0 ∧ ∀ v w, UnitLine A (absc A) v w →
    Factor (coordinate i v) 2 ∧ Factor (w (axis i)) 2 ∧ 0 < coordinate i v * w (axis i)

theorem factor_near_one (hx : 1/2 < |x|) (hy : |x| < 2) : Factor x 2 := by
  have hp := lt_trans (by norm_num : (0:ℝ) < 1/2) hx
  exact ⟨abs_pos.mp hp,hy.le,by rw [abs_inv,inv_eq_one_div,div_le_iff₀ hp]; linarith⟩

theorem near_mark (hl : Leader A l 0) (ha : A (axis i₀) = l • axis i₀) :
    ∀ᶠ B in 𝓝 A, Mark i₀ B := by
  obtain ⟨hg,he⟩ := Spectral.left hl ha
  have hv := hg.selected.1.1.2.2
  rw [he] at hv
  have hc := hg.local_choice.1.continuousAt
  have hf : ContinuousAt (fun B => colTest i₀ (choose (colTest i₀) B)) A :=
    (colTest i₀).continuous.continuousAt.comp hc
  have hh : ContinuousAt (fun B => rowTest i₀ (choose (colTest i₀) B)) A :=
    (rowTest i₀).continuous.continuousAt.comp hc
  have hu : colTest i₀ (choose (colTest i₀) A) = 1 := by rw [col_eq,he]; simp
  have hy : rowTest i₀ (choose (colTest i₀) A) = 1 := hv
  have ho : Ioo ((1:ℝ)/2) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have ho₁ : Ioo ((1:ℝ)/2) 2 ∈ 𝓝 (colTest i₀ (choose (colTest i₀) A)) := by rw [hu]; exact ho
  have ho₂ : Ioo ((1:ℝ)/2) 2 ∈ 𝓝 (rowTest i₀ (choose (colTest i₀) A)) := by rw [hy]; exact ho
  filter_upwards [tested_near hg,hf.eventually ho₁,hh.eventually ho₂]
    with B hb hx hz
  change 1/2 < coordinate i₀ (choose (colTest i₀) B).1 ∧ coordinate i₀ (choose (colTest i₀) B).1 < 2 at hx
  change 1/2 < (choose (colTest i₀) B).2 (axis i₀) ∧ (choose (colTest i₀) B).2 (axis i₀) < 2 at hz
  have hp := lt_trans (by norm_num : (0:ℝ) < 1/2) hx.1
  have hq := lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1
  refine ⟨hb.1,?_⟩
  intro v w hw
  have hh' := mul_pos hp hq
  rcases hb.selected.1.alternatives hb.1 hw with hm|hm
  · have h₁ := congrArg Prod.fst hm
    have h₂ := congrArg Prod.snd hm
    change v = _ at h₁
    change w = _ at h₂
    subst v; subst w
    exact ⟨factor_near_one (by rw [abs_of_pos hp]; exact hx.1) (by rw [abs_of_pos hp]; exact hx.2),
      factor_near_one (by rw [abs_of_pos hq]; exact hz.1) (by rw [abs_of_pos hq]; exact hz.2),hh'⟩
  have h₁ : v = -(choose (colTest i₀) B).1 := congrArg Prod.fst hm
  have h₂ : w = -(choose (colTest i₀) B).2 := congrArg Prod.snd hm
  subst v; subst w
  rw [map_neg,neg_apply,neg_mul_neg]
  exact ⟨factor_near_one (by rw [abs_neg,abs_of_pos hp]; exact hx.1)
    (by rw [abs_neg,abs_of_pos hp]; exact hx.2),factor_near_one
    (by rw [abs_neg,abs_of_pos hq]; exact hz.1) (by rw [abs_neg,abs_of_pos hq]; exact hz.2),hh'⟩

theorem Mark.rescale (h : Mark i₀ (C • A)) (hc : 0 < C) : Mark i₀ A := by
  have hl := leader_scale h.1 (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at hl
  exact ⟨hl,fun _ _ hu => h.2 _ _ (unit_scale hl hu hc)⟩

end Window
end ReturnLaws
