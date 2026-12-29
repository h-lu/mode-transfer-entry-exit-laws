module

public import Statement
public import Proofs.MassFirst

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The exact threshold on the whole enlarged range -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

structure Sweep (S : Shot s) (T : ℝ) (ω₀ : ℝ → ℝ) (e C ξ : ℝ) : Prop where
  stage : S.Stage
  eps : 0 < e
  length : 0 < T
  ordered : e^2 ≤ 1/e^2
  wide : ∀ d ∈ Icc (e^2) (1/e^2), Wide ω₀ e d
  sample : ∀ d, Wide ω₀ e d → S.Sample T e d C ξ
  low : S.NoHit e (e^2) T
  high : ∃ u < 0, S.Hit e (1/e^2) u

namespace Sweep
variable (h : S.Sweep T ω₀ e C ξ)
include h

theorem zone (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (-T) T :=
  ⟨(neg_nonpos.mpr h.length.le).trans ht.1,ht.2⟩

theorem within (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (-S.T₁) S.T₁ :=
  Ioo_subset_Icc_self ((h.sample _ (h.wide _ (left_mem_Icc.mpr h.ordered))).interior (h.zone ht))

theorem alternative (ht : t ∈ Icc (0:ℝ) T) (hd : Wide ω₀ e d) :
    S.NoHit e d t ↔ ¬S.By t e d := by
  have hs := h.sample d hd
  refine ⟨fun hn ⟨_,hu,hh⟩ => (hn.before h.stage (h.within ht) hh).not_ge hu,fun hn => ?_⟩
  exact (hs.model.some.by_or_clear h.stage hs.cone.1.1 (h.within ht)).resolve_left hn

theorem crossed (F : S.Model e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (-S.T₁) S.T₁)
    (hut : u ≤ t) (hd : Wide ω₀ e d) (hv : S.δ ≤ F.surface (u,d)) : S.By t e d :=
  by_contra fun hn => F.crossed h.stage (h.within ht) hu hut hv ((h.alternative ht hd).mpr hn)

theorem switch (ht : t ∈ Icc (0:ℝ) T) :
    Switch {d | Wide ω₀ e d} (S.By t e) (fun d => S.Hit e d t) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [wide_iff ω₀ h.eps,ofPred_mem_eq]
    exact ordConnected_Icc
  · intro d hd hp
    have hs := h.sample _ hd
    have hg := hs.model.some.stays_open h.stage (h.within ht) ((h.alternative ht hd).mpr hp)
    filter_upwards [hg] with r hr hw
    exact (h.alternative ht hw).mp hr
  · rintro d hd ⟨v,hv,hh⟩ hn
    have hs := h.sample _ hd
    let F := hs.model.some
    have hvt := hv.lt_of_ne (fun he => hn (he ▸ hh))
    have hv' := hs.hit_window hh (hv.trans ht.2)
    obtain ⟨a,b,r,q,hx,hy,hm,_⟩ := (F.increasing hs hv' hh).rectangle
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hx.2 hvt)
    have ha : u ∈ Icc (-S.T₁) S.T₁ :=
      ⟨hh.1.1.le.trans hu.le,(hu'.le.trans (min_le_right _ _)).trans (h.within ht).2⟩
    have hb : S.δ < F.surface (u,d) :=
      (F.surface_eq h.stage hh).symm.trans_lt (hm _ hy hx
        ⟨hx.1.trans hu,hu'.trans_le (min_le_left _ _)⟩ hu)
    have hc : Tendsto (fun y => (u,y)) (𝓝 d) (𝓝 (u,d)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hc.eventually ((F.surface_cont h.stage ha d).eventually (lt_mem_nhds hb))]
      with y hy' hw
    exact h.crossed F ht ha (hu'.le.trans (min_le_right _ _)) hw hy'.le
  · intro d hd hh
    have hs := h.sample _ hd
    let F := hs.model.some
    have ht' := h.zone ht
    obtain ⟨a,b,r,q,_,hy,_,hm⟩ := (F.increasing hs ht' hh).rectangle
    have hc : Tendsto (fun y => (t,y)) (𝓝 d) (𝓝 (t,d)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hc.eventually (F.persists hs ht' hh),Ioo_mem_nhds hy.1 hy.2]
      with y hp hy' hw
    refine ⟨fun hb => ?_,fun hle => h.crossed F ht (h.within ht) le_rfl hw ?_⟩
    · by_contra! hlt
      have he : F.surface (t,y) < S.δ :=
        (hm hy' hy hlt).trans_eq (F.surface_eq h.stage hh)
      exact (h.alternative ht hw).mp (hp.1 he) hb
    exact (F.surface_eq h.stage hh).symm.le.trans (hm.monotoneOn hy hy' hle)

theorem target (ht : t ∈ Icc (0:ℝ) T) :
    S.target e t ∈ Icc (e^2) (1/e^2) ∧ S.Hit e (S.target e t) t := by
  have ha := h.wide _ (left_mem_Icc.mpr h.ordered)
  have hb := h.wide _ (right_mem_Icc.mpr h.ordered)
  have hl : ¬S.By t e (e^2) := by
    rintro ⟨_,hu,hh⟩
    have hx := h.within (right_mem_Icc.mpr h.length.le)
    exact (h.low.before h.stage hx hh).not_ge (hu.trans ht.2)
  obtain ⟨v,hv,hh⟩ := h.high
  exact Classical.epsilon_spec ((h.switch ht).exists_cross ha hb h.ordered hl
    ⟨v,hv.le.trans ht.1,hh⟩)

theorem target_wide (ht : t ∈ Icc (0:ℝ) T) : Wide ω₀ e (S.target e t) :=
  h.wide _ (h.target ht).1

theorem actual (ht : t ∈ Icc (0:ℝ) T) : S.Hit e (S.target e t) t := (h.target ht).2

theorem compare (ht : t ∈ Icc (0:ℝ) T) (hd : Wide ω₀ e d) :
    (S.Hit e d t ↔ d = S.target e t) ∧ (S.By t e d ↔ S.target e t ≤ d) ∧
      (S.NoHit e d t ↔ d < S.target e t) := by
  have hs := h.switch ht
  have hi := hs.decide (h.target_wide ht) (h.actual ht) hd
  exact ⟨⟨fun hh => hs.unique hd hh (h.target_wide ht) (h.actual ht),
    fun he => he.symm ▸ h.actual ht⟩,hi,(h.alternative ht hd).trans
      (not_congr hi |>.trans not_le)⟩

theorem interior (ht : t ∈ Icc (0:ℝ) T) : S.target e t ∈ Ioo (e^2) (1/e^2) := by
  have hb := (h.target ht).1
  have hh := h.actual ht
  constructor
  · refine hb.1.lt_of_ne (fun he => ?_)
    rw [← he] at hh
    exact (h.low.before h.stage (h.within (right_mem_Icc.mpr h.length.le)) hh).not_ge ht.2
  refine hb.2.lt_of_ne (fun he => ?_)
  rw [he] at hh
  obtain ⟨v,hv,hu⟩ := h.high
  exact (hv.trans_le ht.1).ne (hu.unique h.stage hh)

theorem anti : StrictAntiOn (S.target e) (Icc 0 T) := by
  intro x hx y hy hxy
  have hb := (h.compare hy (h.target_wide hx)).2.1.mp ⟨x,hxy.le,h.actual hx⟩
  refine hb.lt_of_ne (fun he => ?_)
  have hh := h.actual hy
  rw [he] at hh
  exact hxy.ne ((h.actual hx).unique h.stage hh)

theorem differentiable (ht : t ∈ Icc (0:ℝ) T) :
    ContDiffWithinAt ℝ ∞ (S.target e) (Icc 0 T) t ∧
    derivWithin (S.target e) (Icc 0 T) t < 0 := by
  have hs := h.sample _ (h.target_wide ht)
  let F := hs.model.some
  have hh := h.actual ht
  obtain ⟨g,hg,hc,hneg,he⟩ := (F.increasing hs (h.zone ht) hh).branch
  have hy : Tendsto (fun u => (u,g u)) (𝓝 t) (𝓝 (t,S.target e t)) := by
    rw [← hg]
    exact continuousAt_id.prodMk_nhds hc.continuousAt
  have hm : g t ∈ Ioo (e^2) (1/e^2) := hg.symm ▸ h.interior ht
  have hi := hc.continuousAt.eventually (Ioo_mem_nhds hm.1 hm.2)
  have hp := hy.eventually (F.persists hs (h.zone ht) hh)
  have hu : S.target e =ᶠ[𝓝[Icc 0 T] t] g := by
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hi.filter_mono nhdsWithin_le_nhds,hp.filter_mono nhdsWithin_le_nhds] with u hu he' hi' hp'
    have ha : S.Hit e (g u) u := hp'.2 (he'.trans (F.surface_eq h.stage hh))
    exact ((h.compare hu (h.wide _ (Ioo_subset_Icc_self hi'))).1.mp ha).symm
  refine ⟨hc.contDiffWithinAt.congr_of_eventuallyEq hu hg.symm,?_⟩
  rw [hu.derivWithin_eq hg.symm,
    (hc.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc h.length _ ht)]
  exact hneg

theorem thresholds : S.Thresholds T ω₀ e :=
  ⟨fun _ ht => (h.differentiable ht).1,h.anti,fun _ ht =>
    ⟨(h.target ht).1,h.target_wide ht,h.actual ht,(h.differentiable ht).2,fun _ => h.compare ht⟩⟩

end Sweep
end Shot
end ReturnLaws
