module

public import Statement
public import Proofs.LeaderLocal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A smooth sign choice for unit columns and their duals -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n : ℕ} {A B : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}

theorem Leader.mono (h : Leader A l γ) {δ : ℝ} (hd : δ ≤ γ) : Leader A l δ :=
  ⟨h.1,fun z hz hne => (h.2 z hz hne).trans_le (sub_le_sub_left hd _)⟩

theorem UnitLine.alternatives (h : UnitLine A l v w) (hl : Leader A l 0)
    (h' : UnitLine A l r u) : (r,u) = (v,w) ∨ (r,u) = -(v,w) := by
  have he := h.1.rigid hl h'.1.1
  have ht := congrArg norm he
  rw [norm_smul,h.2,h'.2,mul_one,Real.norm_eq_abs] at ht
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht.symm with hm|hm
  · rw [hm,one_smul] at he
    subst r
    exact Or.inl (Prod.ext rfl (h.1.unique hl h'.1))
  rw [hm,neg_one_smul] at he
  subst r
  have hu : EigenLine A l (-v) (-w) := by
    have he : (-1:ℝ) • w = -w := by ext x; simp
    simpa only [inv_neg,inv_one,he,neg_one_smul] using h.1.rescale (c := -1) (by norm_num)
  exact Or.inr (Prod.ext rfl (hu.unique hl h'.1))

namespace Spectral
abbrev Pair (n : ℕ) := Vec n × Row n
abbrev Test (n : ℕ) := Pair n →L[ℝ] ℝ

def Selected (φ : Test n) (A : Op n) (z : Pair n) :=
  UnitLine A (absc A) z.1 z.2 ∧ 0 < φ z

def Good (φ : Test n) (A : Op n) (γ : ℝ) :=
  Leader A (absc A) γ ∧ ∃ z, Selected φ A z

def choose (φ : Test n) (A : Op n) := Classical.epsilon (Selected φ A)

variable {φ : Test n} {z y : Pair n}

theorem Selected.unique (h : Selected φ A z) (hl : Leader A (absc A) 0)
    (hu : Selected φ A y) : y = z := by
  rcases h.1.alternatives hl hu.1 with hh|hh
  · exact hh
  have hn : y = -z := hh
  exfalso
  have hp := hu.2
  rw [hn,map_neg] at hp
  exact h.2.not_ge (neg_pos.mp hp).le

theorem Good.selected (h : Good φ A γ) : Selected φ A (choose φ A) :=
  Classical.epsilon_spec h.2

theorem Good.mono (h : Good φ A γ) {δ : ℝ} (hd : δ ≤ γ) : Good φ A δ :=
  ⟨h.1.mono hd,h.2⟩

theorem Good.local_choice (h : Good φ A 0) :
    ContDiffAt ℝ ∞ (choose φ) A ∧ ∃ δ > 0, ∀ᶠ B in 𝓝 A, Good φ B δ := by
  have hp := h.selected
  obtain ⟨δ,hd,f,hf,hc,hh⟩ := h.1.unit_branch hp.1
  have h₀ : 0 < φ (f A) := by rw [hf]; exact hp.2
  have hu : ∀ᶠ B in 𝓝 A, Good φ B δ ∧ Selected φ B (f B) := by
    filter_upwards [hh,(φ.continuous.continuousAt.comp hc.continuousAt).eventually (lt_mem_nhds h₀)]
      with B hB h₁
    exact ⟨⟨hB.1,_,hB.2,h₁⟩,hB.2,h₁⟩
  exact ⟨hc.congr_of_eventuallyEq (hu.mono fun _ hb =>
    hb.2.unique (hb.1.1.weaken hd.le) hb.1.selected),δ,hd,hu.mono fun _ hb => hb.1⟩

end Spectral
end ReturnLaws
