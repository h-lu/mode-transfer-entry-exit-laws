module

public import Statement
public import Proofs.DuoLocal
public import Proofs.MovingFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smoothness of the discriminant and openness of the cyclic row test -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

def Tested (A : Op n) (p : Row n) :=
  ∃ T, SplitPair A T ∧ InversePair (test A p T) (test A p T).inverse

theorem Tested.in_frame (h : Tested A p) (hu : SplitPair A U) :
    InversePair (test A p U) (test A p U).inverse := by
  obtain ⟨T,ht,hc⟩ := h
  exact test_transfer ht hu hc

theorem cd_entry (i j : Fin n) : ContDiff ℝ ∞ (fun A : Op n => mat A i j) := by
  simp only [mat_entry]
  exact (coordinate i).contDiff.comp (contDiff_id.clm_apply contDiff_const)

theorem cd_trace : ContDiff ℝ ∞ (fun A : Op 2 => (mat A).trace) := by
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  exact (cd_entry _ _).add (cd_entry _ _)

theorem cd_det : ContDiff ℝ ∞ (fun A : Op 2 => (mat A).det) := by
  simp only [Matrix.det_fin_two]
  exact ((cd_entry _ _).mul (cd_entry _ _)).sub ((cd_entry _ _).mul (cd_entry _ _))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : E}
  {F S : E → Op n} {L : E → Row n}

theorem cd_test (hf : ContDiffAt ℝ ∞ F d) (hl : ContDiffAt ℝ ∞ L d) (hs : ContDiffAt ℝ ∞ S d) :
    ContDiffAt ℝ ∞ (fun t => test (F t) (L t) (S t)) d := by
  have hy := hs.clm_comp (contDiffAt_const (c := insertAt n 2 0))
  exact (cd_outer (hl.clm_comp hy) contDiffAt_const).add
    (cd_outer ((hl.clm_comp hf).clm_comp hy) contDiffAt_const)

theorem Tested.eventually (h : Tested (F d) (L d))
    (hf : ContDiffAt ℝ ∞ F d) (hl : ContDiffAt ℝ ∞ L d) :
    ∀ᶠ t in 𝓝 d, Tested (F t) (L t) := by
  obtain ⟨T,ht,hc⟩ := h
  obtain ⟨S,he,hs,hq⟩ := local_split ht
  have hu : (test (F d) (L d) (S (F d))).IsInvertible := by rw [he]; exact inversePair_iff.mp hc
  filter_upwards [hf.continuousAt.eventually hq,
    (cd_test hf hl (hs.comp d hf)).continuousAt.eventually hu.eventually_nhds] with t hv hi
  exact ⟨S (F t),hv,inversePair_iff.mpr hi⟩

theorem cd_conjugate (hf : ContDiffAt ℝ ∞ F d) (hs : ContDiffAt ℝ ∞ S d)
    (hi : InversePair (S d) (S d).inverse) :
    ContDiffAt ℝ ∞ (fun t => (S t).inverse * F t * S t) d :=
  ((((inversePair_iff.mp hi).contDiffAt_map_inverse).comp d hs).mul hf).mul hs

theorem cd_head (g : ℕ) (hf : ContDiffAt ℝ ∞ F d) :
    ContDiffAt ℝ ∞ (fun t => groupBlock g (F t)) d :=
  (contDiffAt_const.clm_comp hf).clm_comp contDiffAt_const

theorem cd_tail (g : ℕ) (hf : ContDiffAt ℝ ∞ F d) :
    ContDiffAt ℝ ∞ (fun t => lowerBlock g (F t)) d :=
  (contDiffAt_const.clm_comp hf).clm_comp contDiffAt_const
end

theorem cd_disc (h : SplitPair A T) : ContDiffAt ℝ ∞ PairCuts.discriminant A := by
  obtain ⟨S,ht,hs,he⟩ := local_split h
  have hq := cd_head 2 (cd_conjugate contDiffAt_id hs he.self_of_nhds.2.1)
  have hr := cd_trace.contDiffAt.comp A hq
  have hd := cd_det.contDiffAt.comp A hq
  apply ((hr.pow 2).sub ((contDiffAt_const (c := 4)).mul hd)).congr_of_eventuallyEq
  exact he.mono fun _ hb => discriminant hb

end Duo
end ReturnLaws
