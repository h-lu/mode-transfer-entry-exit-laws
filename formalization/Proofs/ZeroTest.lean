module

public import Statement
public import Proofs.ZeroSimple
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Terminal comparisons at every section after two -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}

theorem Slice.later (h : D.Slice M) (r₀ : Regime e M) (hy : D.Hit e ν s)
    (ht : t ∈ Ioc s 4) : 1 < ‖D.Y e ν t‖ := by
  have hx : s ∈ Icc (2:ℝ) 4 := ⟨(h.first_late r₀ hy).le,hy.1⟩
  have he := hy.2.2.2.1
  have hh : StrictAntiOn (fun t => -(‖D.Y e ν t‖^2)) (Icc s 4) := by
    apply strictAnti_of_slope
    intro t ht
    obtain ⟨p,hp,hpos⟩ := h.rising r₀ hx he ht
    exact ⟨_,hp.neg.mono (Icc_subset_Icc_left (by linarith only [hx.1])),neg_lt_zero.mpr hpos⟩
  have ht' := hh (left_mem_Icc.mpr hx.2) (show t ∈ Icc s (4:ℝ) from ⟨ht.1.le,ht.2⟩) ht.1
  simp only [he,neg_lt_neg_iff] at ht'
  exact (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ht'

theorem Slice.at_unit (h : D.Slice M) (r₀ : Regime e M)
    (ht : t ∈ Icc (2:ℝ) 4) (hu : ‖D.Y e ν t‖ = 1) : D.Hit e ν t := by
  obtain ⟨he,hi⟩ := h.before_two r₀ ν
  obtain ⟨s,hs,hf⟩ := first_of_end_ge (by norm_num) ht.1 he hi
    ((h.terminal_ode e ν).cont.mono (Icc_subset_Icc_right ht.2)) hu.ge
  have hh : D.Hit e ν s := ⟨hs.2.trans ht.2,hf⟩
  rcases hs.2.eq_or_lt with hst|hlt
  · exact hst ▸ hh
  exact (hu.not_gt (h.later r₀ hh ⟨hlt,ht.2⟩)).elim

namespace Atlas

structure Readout (D : Oscillator) (e ν : ℝ) : Prop where
  inside : Inside (D.Y e ν) 1 (-3) 4 ↔ ‖D.Y e ν 4‖ < 1
  zero : D.Y e ν 4 1 = 0 → ‖D.Y e ν 4‖ ≤ e
  unit : ∀ t ∈ Icc (2:ℝ) 4, ‖D.Y e ν t‖ = 1 → D.Hit e ν t
  later : ∀ s, D.Hit e ν s → ∀ t ∈ Ioc s 4, 1 < ‖D.Y e ν t‖

theorem readout (hD : D.Analytic) : Small fun e => ∀ ν ∈ band, Readout D e ν := by
  obtain ⟨M,hm⟩ := hD.holomorphic.bound
  obtain ⟨C,_,ξ,hξ,ht⟩ := hD.uniform
  filter_upwards [ht,ScaleLimit.linear hξ C,small_regime (one_pos.trans_le hm.2.1)] with e h he hr
  intro ν hv
  exact ⟨(hm.slice.first_iff hr ν).2,fun hz => ((h ν hv).1.zero_bound hz).trans he,
    fun _ hx hy => hm.slice.at_unit hr hx hy,fun _ hy _ hz => hm.slice.later hr hy hz⟩

structure Global (D : Oscillator) (w : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  test : ∀ e ∈ Ioo (0:ℝ) δ, ∀ ν ∈ band, Readout D e ν
  localize : ∀ e ν j x, Strip w x → Coord j x e ν → e < δ →
    (D.Y e ν 4 1 = 0 ∨ ‖D.Y e ν 4‖ ≤ 1) → dist x w < width/2

theorem global (hD : D.Analytic) (hw : D.Center w) : ∃ δ, Global D w δ := by
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((readout hD).and (localization hD hw (half_pos width_pos)))
  refine ⟨δ,hδ,fun _ he => (hh he).1,?_⟩
  intro e ν j x hx hq he hy
  apply (hh ⟨hq.1,he⟩).2 ν j x hx hq
  rcases hy with hz|hn
  · rw [scaled_norm D hq.1,hz,norm_zero,mul_zero]
    exact (Real.exp_pos _).le
  exact observation_small hq.1 hq.2.1 hn

theorem high (hD : D.Analytic) (w : ℂ) (J : ℤ) :
    Small fun e => ∀ ν j x, Strip w x → Coord j x e ν →
      (D.Y e ν 4 1 = 0 ∨ ‖D.Y e ν 4‖ ≤ 1) → J ≤ j := by
  obtain ⟨L,_,hb⟩ := bounded hD w
  filter_upwards [hb,large_index L J] with e h₁ h₂
  intro ν j x hx hq hy
  apply h₂ ν j x _ hq
  apply h₁ ν j x hx hq
  rcases hy with hz|hn
  · rw [scaled_norm D hq.1,hz,norm_zero,mul_zero]
    exact (Real.exp_pos _).le
  exact observation_small hq.1 hq.2.1 hn

theorem disk (w : ℂ) :
    ∀ᶠ j : ℤ in atTop, ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ (parameters j) x ∧
      Coord j x (parameters j x).1 (parameters j x).2 ∧ (parameters j x).1 ≤ 2/(j:ℝ) := by
  let L := ‖w‖+3
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [Base.tiny (window hL),eventually_gt_atTop (1:ℤ)] with j h₁ hj
  obtain ⟨e,ν,hb⟩ := reference hj
  have hw := h₁ e ν hb j ν hb
  intro x hx
  have hx' : x ∈ ball (0:ℂ) L := by
    rw [mem_closedBall,dist_eq_norm] at hx
    rw [mem_ball,dist_zero_right]
    unfold L; linarith only [hx,norm_le_norm_add_norm_sub' x w]
  have hc := ball_subset_closedBall hx'
  have hq := hw.coord hc
  have hp := (hw.range hc).1
  rw [price,le_div_iff₀ hq.1] at hp
  refine ⟨hw.smooth hx',hq,?_⟩
  rw [le_div_iff₀ hb.jpos]
  linarith only [hp]

theorem uniform_small (w : ℂ) {Q : ℝ → Prop} (h : Small Q) :
    ∀ᶠ j : ℤ in atTop, ∀ x ∈ closedBall w 1, Q (parameters j x).1 := by
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [disk w,one_over.eventually (ScaleLimit.mul_small 2 hb)] with j hd hj
  rw [mul_one_div] at hj
  intro x hx
  exact hh ⟨(hd x hx).2.1.1,(hd x hx).2.2.trans_lt hj⟩

end Atlas
end Oscillator
end ReturnLaws
