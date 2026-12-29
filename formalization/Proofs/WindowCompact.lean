module

public import Statement
public import Proofs.TurningStable

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The current potentials range over a compact C-six family -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

theorem compact_potentials {Q : Param → ℝ → ℝ} {S : Set Param} (hs : IsCompact S)
    (hab : a < b)
    (hd : ∀ p ∈ S, ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry Q) (p,t))
    (ht : ∀ p ∈ S, ∃ l r, Turns (Q p) a l r b) : Airy.Compact a b (Q '' S) := by
  have hx {p} (hp : p ∈ S) {t} (hu : t ∈ Icc a b) : ContDiffAt ℝ ∞ (Q p) t :=
    (hd p hp _ hu).comp t (f := fun y => (p,y)) (by fun_prop)
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨fun _ hu => ((hx hp hu).of_le (by simp)).contDiffWithinAt,ht p hp⟩
  intro g hg
  choose z hz he using hg
  obtain ⟨p,hp,φ,hφ,hpq⟩ := hs.tendsto_subseq hz
  refine ⟨Q p,mem_image_of_mem _ hp,φ,hφ,?_⟩
  intro j _ tol htol
  let D := fun q : Site => iteratedDeriv j (Q q.1) q.2
  have hu : ∀ᶠ y in 𝓝 p, ∀ t ∈ Icc a b, |D (y,t) - D (p,t)| < tol := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t hm
    have hc : ContinuousAt D (p,t) := (cd_spatial (hd _ hp _ hm) j).continuousAt
    have hc' := hc.comp (f := fun q : Site => (p,q.2)) (x := (p,t))
      (continuousAt_const.prodMk continuousAt_snd)
    exact (hc.sub hc').abs.eventually (gt_mem_nhds (by simpa using htol))
  filter_upwards [hpq.eventually hu] with i hi t hm
  rw [← he,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hx (hz (φ i)) hm).of_le (by simp)) hm,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) ((hx hp hm).of_le (by simp)) hm]
  exact hi _ hm

namespace Family
variable (h : W.Family F)
include h

theorem compact : ∃ 𝒦, Airy.Compact W.a W.b 𝒦 ∧ ∀ᶠ p in 𝓝 0, W.potential F p ∈ 𝒦 := by
  obtain ⟨P⟩ := h.profile
  have hc : ∀ᶠ p in 𝓝 0, ∀ t ∈ Icc W.a W.b,
      ContDiffAt ℝ ∞ (Function.uncurry (W.potential F)) (p,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => h.potential_smooth ht
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hc.and P.stable)
  let S := closedBall (0:Param) (r/2)
  have hv := (closedBall_subset_ball (half_lt_self hr)).trans hs
  refine ⟨W.potential F '' S,compact_potentials (isCompact_closedBall _ _) h.span
    (fun _ hp => (hv hp).1) (fun _ hp => ⟨_,_,(hv hp).2⟩),?_⟩
  exact (eventually_mem_set.mpr (closedBall_mem_nhds _ (half_pos hr))).mono
    fun _ hp => mem_image_of_mem _ hp

end Family

end Window
end ReturnLaws
