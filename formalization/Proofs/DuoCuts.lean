module

public import Statement
public import Proofs.DuoFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Lifting the prescribed cuts without moving their endpoints or their rows -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

variable {F : ℝ → Op n}

theorem turn_transfer {Q R : ℝ → ℝ} (h : Turns Q a l r b) (he : EqOn R Q (Icc a b)) :
    Turns R a l r b := by
  obtain ⟨hal,hlr,hrb,hl,hr,hL,hR,hn,hp⟩ := h
  have hs (t) (ht : t ∈ Ioo a b) : R =ᶠ[𝓝 t] Q :=
    (eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)).mono fun _ hu => he hu
  have hu := hs _ ⟨hal,hlr.trans hrb⟩
  have hv := hs _ ⟨hal.trans hlr,hrb⟩
  refine ⟨hal,hlr,hrb,hu.eq_of_nhds.trans hl,hv.eq_of_nhds.trans hr,
    hu.deriv_eq.trans_ne hL,hv.deriv_eq.trans_ne hR,?_,?_⟩
  · intro t ht
    rw [he (show t ∈ Icc a b from ⟨(hal.trans ht.1).le,(ht.2.trans hrb).le⟩)]
    exact hn t ht
  intro t ht
  have hm : t ∈ Icc a b := by
    rcases ht with hh|hh
    · exact ⟨hh.1,(hh.2.trans (hlr.trans hrb)).le⟩
    exact ⟨((hal.trans hlr).trans hh.1).le,hh.2⟩
  rw [he hm]
  exact hp t ht

theorem lift_one (hf : ContDiff ℝ ∞ F) {C : PairCuts n} (h : C.Isolated F) :
    ∃ W : Window n, W.toPairCuts = C ∧ W.Hyp F := by
  obtain ⟨hp,hd,hs⟩ := h
  have hab := (hd.1.trans (hd.2.1.trans hd.2.2.1)).le
  obtain ⟨S,hc,ht⟩ := smooth_frame hf hab fun t hu => (hs t hu).imp fun _ hq => hq.1
  let W : Window n := ⟨C,S⟩
  refine ⟨W,rfl,turn_transfer hd ?_,hp,hc,fun t hu => ⟨ht t hu,?_⟩⟩
  · intro t hu
    exact (discriminant (ht t hu)).symm
  exact Tested.in_frame (p := C.p t) (hs t hu) (ht t hu)

theorem lift (hf : ContDiff ℝ ∞ F) : PairCuts.Lift F := by
  intro xs h
  have hfun (C : PairCuts n) : ∃ W : Window n, W.toPairCuts = C ∧ (C.Isolated F → W.Hyp F) := by
    by_cases hc : C.Isolated F
    · obtain ⟨W,hw,hq⟩ := lift_one hf hc
      exact ⟨W,hw,fun _ => hq⟩
    exact ⟨⟨C,0⟩,rfl,fun h => (hc h).elim⟩
  choose w he hw using hfun
  refine ⟨xs.map w,?_,?_,?_,?_⟩
  · simp [List.map_map,Function.comp_def,he]
  · rw [List.pairwise_map]
    exact h.1.imp fun {C D} hc => by rw [he,he]; exact hc
  · intro W hW
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hW
    exact hw C (h.2.1 C hC)
  · intro t ht
    apply h.2.2 t
    intro C hC
    have hu := ht (w C) (List.mem_map_of_mem hC)
    rwa [he] at hu

end Duo
end ReturnLaws
