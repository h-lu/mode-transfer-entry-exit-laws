module

public import Statement
public import Proofs.DuoTransport
public import Proofs.DuoTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A smooth frame on an entire extended interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

variable {F : ℝ → Op n}

theorem extend_left {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, p t) :
    ∃ l < a, ∀ t ∈ Icc l a, p t := by
  obtain ⟨c,d,ha,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨l,hc,hl⟩ := exists_between ha.1
  exact ⟨l,hl,fun _ ht => hd ⟨hc.trans_le ht.1,ht.2.trans_lt ha.2⟩⟩

theorem extend_right {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 b, p t) :
    ∃ r, b < r ∧ ∀ t ∈ Icc b r, p t := by
  obtain ⟨c,d,hb,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r,hr,hu⟩ := exists_between hb.2
  exact ⟨r,hr,fun _ ht => hd ⟨hb.1.trans_le ht.1,ht.2.trans_lt hu⟩⟩

theorem extend {p : ℝ → Prop} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ u in 𝓝 t, p u) :
    ∃ l < a, ∃ r, b < r ∧ ∀ t ∈ Icc l r, p t := by
  obtain ⟨l,hl,hL⟩ := extend_left (h a (left_mem_Icc.mpr hab))
  obtain ⟨r,hr,hR⟩ := extend_right (h b (right_mem_Icc.mpr hab))
  refine ⟨l,hl,r,hr,fun t ht => ?_⟩
  rcases le_total t a with he|he
  · exact hL t ⟨ht.1,he⟩
  rcases le_total t b with hu|hu
  · exact (h t ⟨he,hu⟩).self_of_nhds
  · exact hR t ⟨hu,ht.2⟩

theorem smooth_frame (hf : ContDiff ℝ ∞ F) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ T, SplitPair (F t) T) :
    ∃ S : ℝ → Op n, SmoothNear S (Icc a b) ∧ ∀ t ∈ Icc a b, SplitPair (F t) (S t) := by
  let J := fun t => pairProj (F t)
  have hp (t) (ht : t ∈ Icc a b) :
      ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ J u ∧ ∀ᶠ v in 𝓝 u, J v * J v = J v := by
    obtain ⟨T,ht⟩ := h _ ht
    obtain ⟨S,_,_,he⟩ := local_split ht
    filter_upwards [(hf.continuous.continuousAt.eventually he).eventually_nhds] with u hu
    exact ⟨(proj_smooth hu.self_of_nhds).comp u hf.contDiffAt,hu.mono fun _ hv => proj_sq hv⟩
  obtain ⟨l,hl,r,hr,hj⟩ := extend hab hp
  have hc : ContDiffOn ℝ ∞ (generator J) (Icc l r) :=
    fun t ht => (generator_cd (hj t ht).1).contDiffWithinAt
  have hv := evolves_of_continuous hc.continuousOn 1
  have hsub : Icc a b ⊆ Ioo l r := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have ha := left_mem_Icc.mpr hab
  have ha' := Ioo_subset_Icc_self (hsub ha)
  obtain ⟨T,ht⟩ := h _ ha
  let S := fun t => evol (generator J) 1 t a * T
  refine ⟨S,⟨_,isOpen_Ioo,hsub,(evol_cd (hc.mono Ioo_subset_Icc_self) hv ha').mul
    contDiffOn_const⟩,?_⟩
  intro t hu
  have hu' := Ioo_subset_Icc_self (hsub hu)
  have hi : InversePair (evol (generator J) 1 t a) (evol (generator J) 1 a t) :=
    ⟨(hv.chain hu' ha' hu').trans (hv.self hu'),(hv.chain ha' hu' ha').trans (hv.self ha')⟩
  have hw := hi.prod ht.2.1
  obtain ⟨U,hU⟩ := h _ hu
  apply of_aligned hU
  · unfold S; rw [hw.inv_eq]; exact hw
  have he := transport hc.continuousOn
    (fun u hx => ⟨(hj u hx).1.differentiableAt (by simp),(hj u hx).2⟩) ha' hu'
  change J t * (_ * T) = (_ * T) * headProj n 2
  rw [← mul_assoc,he,mul_assoc,show J a * T = _ from proj_mul ht,← mul_assoc]

end Duo
end ReturnLaws
