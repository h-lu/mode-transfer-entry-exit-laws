module

public import Statement
public import Proofs.CutAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The rate correction for one physical cut, including both endpoints -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

/-- The displacement of the action is constant throughout the terminal interval. -/
def cutShift (P : Passage n d 1) (f : ℝ → ℝ) :=
  ∫ x in P.left onlyCut..P.right onlyCut, f x - P.lam x

theorem split_action {w : ℝ → ℝ} (hp : P.EntrySide γ) (hv : P.Rate e η)
    (ht : t ∈ Icc P.u P.v) (hf : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut))
    (hin : EqOn w f (Icc (P.left onlyCut) (P.right onlyCut)))
    (hout : ∀ x ∈ Icc P.a P.v, x ∉ Icc (P.left onlyCut) (P.right onlyCut) → w x = P.lam x) :
    (∫ x in P.a..t, w x) = P.S t + P.cutShift f := by
  let u := P.left onlyCut
  let v := P.right onlyCut
  obtain ⟨hu,huv,hv'⟩ := hp.cuts onlyCut
  have ht' : v ≤ t := hv'.le.trans ht.1
  have h₀ := (hp.left onlyCut).1
  have h₁ := (hp.right onlyCut).1
  have h₂ := (hp.finish ht).1
  have ha := hv.lam_section hp.start.1 h₀
  have hb := hv.lam_section h₀ h₁
  have hc := hv.lam_section h₁ h₂
  have hL : EqOn w P.lam (Ioo P.a u) := fun x hx => hout x
    ⟨hx.1.le,hx.2.le.trans h₀.2⟩ (fun hz => hx.2.not_ge hz.1)
  have hR : EqOn w P.lam (Ioo v t) := fun x hx => hout x
    ⟨h₁.1.trans hx.1.le,hx.2.le.trans ht.2⟩ (fun hz => hx.1.not_ge hz.2)
  have hA := ha.congr_uIoo (g := w) (by rw [uIoo_of_le hu.le]; exact hL.symm)
  have hB := hf.congr_uIoo (g := w) (by rw [uIoo_of_le huv.le]; exact hin.symm.mono Ioo_subset_Icc_self)
  have hC := hc.congr_uIoo (g := w) (by rw [uIoo_of_le ht']; exact hR.symm)
  unfold S cutShift
  rw [← intervalIntegral.integral_add_adjacent_intervals (hA.trans hB) hC,
    ← intervalIntegral.integral_add_adjacent_intervals hA hB,
    intervalIntegral.integral_congr_Ioo_of_le hu.le hL,
    intervalIntegral.integral_congr_Ioo_of_le ht' hR,
    intervalIntegral.integral_congr_Ioo_of_le huv.le (hin.mono Ioo_subset_Icc_self),
    ← intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
    ← intervalIntegral.integral_add_adjacent_intervals ha hb,intervalIntegral.integral_sub hf hb]
  simp only [v]
  ring

theorem Rate.one_cut (hv : P.Rate e η) (hp : P.EntrySide γ) (ht : t ∈ Icc P.u P.v) :
    P.action e t = P.S t + P.cutShift (P.rate e) := by
  refine split_action hp hv ht (hv.section_integral (hp.left _).1 (hp.right _).1) (fun _ _ => rfl) ?_
  intro x hx h
  apply hv.off x hx
  intro z
  rwa [Subsingleton.elim z onlyCut]

theorem withCut_action (hp : P.EntrySide γ) (hv : P.Rate e η) (ht : t ∈ Icc P.u P.v)
    (hf : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut)) :
    (P.withCut f).action e t = P.S t + P.cutShift f :=
  split_action (P := P) (w := (P.withCut f).rate e) hp hv ht hf
    (fun _ hx => ite_eq_left hx) (fun _ _ hx => ite_eq_right hx)

end Passage
end ReturnLaws
