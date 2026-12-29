module

public import Statement
public import Proofs.MassLevel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Persistence of the *first* hit under joint perturbations -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem Sample.interior (h : S.Sample T e d C ξ) (ht : t ∈ Icc (-T) T) :
    t ∈ Ioo (-S.T₁) S.T₁ := by
  have hl : T < S.T₁ := by linarith only [h.window,h.stage.length]
  exact ⟨(neg_lt_neg hl).trans_le ht.1,ht.2.trans_lt hl⟩

theorem Sample.hit_window (h : S.Sample T e d C ξ) (hh : S.Hit e d t) (ht : t ≤ T) :
    t ∈ Icc (-T) T :=
  ⟨(h.signs.1.before h.stage (Ioo_subset_Icc_self
    (h.interior (left_mem_Icc.mpr (neg_le_self h.length.le)))) hh).le,ht⟩

namespace Model
variable (F : S.Model e)

theorem strict (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁) (hn : S.NoHit e d t)
    (hx : x ∈ Icc S.start (S.D.X t)) : ‖F.path d x‖ < S.δ := by
  have hv := F.of_lives (hs.span ht).2 hn.1 (fun _ hy => (hn.2.2.1 _ hy).le)
  rw [← (hv.mono (Icc_subset_uIcc hx)).eq]
  exact hn.2.2.1 _ hx

include F in
theorem stays_open (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁) (hn : S.NoHit e d t) :
    ∀ᶠ y in 𝓝 d, S.NoHit e y t := by
  filter_upwards [F.separation (fun _ hx => F.strict hs ht hn hx)] with y hy
  exact F.no_hit hs ht hy

theorem crossed (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁)
    (hu : u ∈ Icc (-S.T₁) S.T₁) (hut : u ≤ t) (hh : S.δ ≤ F.surface (u,d)) :
    ¬S.NoHit e d t := by
  intro hn
  exact hh.not_gt (F.strict hs ht hn ⟨(hs.full hu).1,hs.mono.monotoneOn hu ht hut⟩)

theorem persists (h : S.Sample T e d C ξ) (ht : t ∈ Icc (-T) T) (hh : S.Hit e d t) :
    ∀ᶠ z in 𝓝 (t,d),
      (F.surface z < S.δ → S.NoHit e z.2 z.1) ∧ (F.surface z = S.δ → S.Hit e z.2 z.1) := by
  obtain ⟨a,b,r,q,hx,hy,hm,_⟩ := (F.increasing h ht hh).rectangle
  have hl := h.interior ht
  obtain ⟨v,hv,hvt⟩ := exists_between (max_lt hx.1 hl.1)
  have hv' : v ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt hv,hvt.trans hx.2⟩
  have hv'' : v ∈ Icc (-S.T₁) S.T₁ :=
    ⟨(le_max_right _ _).trans hv.le,(hvt.trans hl.2).le⟩
  have hc := h.stage.mono hv'' (Ioo_subset_Icc_self hl) hvt
  have hb (x) (hx' : x ∈ Icc S.start (S.D.X v)) : ‖F.path d x‖ < S.δ := by
    have hx'' : x ∈ Ico S.start (S.D.X t) := ⟨hx'.1,hx'.2.trans_lt hc⟩
    rw [← ((F.of_stop h.stage (.inl hh)).mono (Icc_subset_uIcc (Ico_subset_Icc_self hx''))).eq]
    exact hh.2.2.1.2.2 _ hx''
  have ht' : ∀ᶠ x in 𝓝 t, x ∈ Ioo (-S.T₁) S.T₁ ∧ x ∈ Ioo a b ∧ v < x :=
    Eventually.and (Ioo_mem_nhds hl.1 hl.2)
      (Eventually.and (Ioo_mem_nhds hx.1 hx.2) (lt_mem_nhds hvt))
  have hd := (F.separation hb).and (show ∀ᶠ y in 𝓝 d, y ∈ Ioo r q from Ioo_mem_nhds hy.1 hy.2)
  filter_upwards [continuousAt_fst.eventually ht',continuousAt_snd.eventually hd]
    with z hz hz'
  have hu := Ioo_subset_Icc_self hz.1
  have hs (he : F.surface z ≤ S.δ) (x) (hxx : x ∈ Ico S.start (S.D.X z.1)) :
      ‖F.path z.2 x‖ < S.δ := by
    rcases le_total x (S.D.X v) with hxv|hxv
    · exact hz'.1 x ⟨hxx.1,hxv⟩
    obtain ⟨w,hw,hw'⟩ := h.stage.coord.cover hv'' hu hz.2.2.le
      (show x ∈ Icc (S.D.X v) (S.D.X z.1) from ⟨hxv,hxx.2.le⟩)
    have hwz : w < z.1 := hw.2.lt_of_ne (fun eq => hxx.2.ne (eq ▸ hw'.symm))
    have hw'' : w ∈ Ioo a b := ⟨hv'.1.trans_le hw.1,hwz.trans hz.2.1.2⟩
    rw [← hw']
    exact (hm _ hz'.2 hw'' hz.2.1 hwz).trans_le he
  refine ⟨fun he => F.no_hit h.stage hu ?_,fun he =>
    F.hit h.stage ⟨hz.1.1,hz.1.2.le⟩ he (hs he.le)⟩
  intro x hxx
  rcases hxx.2.eq_or_lt with rfl|hl'
  · exact he
  exact hs he.le _ ⟨hxx.1,hl'⟩

end Model
end Shot
end ReturnLaws
