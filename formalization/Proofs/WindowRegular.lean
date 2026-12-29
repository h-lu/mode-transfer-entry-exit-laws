module

public import Statement
public import Proofs.WindowBlocks
public import Proofs.WindowWave
public import Proofs.UniformTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Local regularity of the full change of basis and its fourth-order residual -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded

structure LocalData (W : Window n) (F : ℝ → ℝ → Op n) (u : Site) : Prop where
  frame : ContDiffAt ℝ ∞ (fun q : Site => W.frame3 (F q.1.1) q.1.2 q.2) u
  inv : InversePair (W.frame3 (F u.1.1) u.1.2 u.2) (W.frame3 (F u.1.1) u.1.2 u.2).inverse
  exact_cd : ContDiffAt ℝ ∞ (fun q : Site => W.raw (F q.1.1) q.1.2 q.2) u
  model : ContDiffAt ℝ ∞ (fun q : Site => W.blocks (F q.1.1) q.1.2 q.2) u

theorem LocalData.inverse {u : Site} (h : W.LocalData F u) :
    ContDiffAt ℝ ∞ (fun q : Site => (W.frame3 (F q.1.1) q.1.2 q.2).inverse) u :=
  ((inversePair_iff.mp h.inv).contDiffAt_map_inverse (n := ∞)).comp u
    (f := fun q : Site => W.frame3 (F q.1.1) q.1.2 q.2) h.frame

theorem LocalData.lower {u : Site} (h : W.LocalData F u) :
    ContDiffAt ℝ ∞ (fun q : Site => W.rest (F q.1.1) q.1.2 q.2) u :=
  (contDiffAt_const.clm_comp h.model).clm_comp contDiffAt_const

namespace Family
variable (h : W.Family F)
include h

theorem local_data (ht : t ∈ Icc W.a W.b) : ∀ᶠ q in 𝓝 (0,t), W.LocalData F q := by
  have hr : ∀ᶠ p in 𝓝 (embed (0,t)), (W.bundle F).Regular 3 p := by
    rw [embed_zero]
    exact (h.near ht 3).mono fun p hp => hp.2 3 le_rfl
  let π := fun q : Site => (includeParam q.1.1,(0:ℝ),q.2)
  have hp : ContDiff ℝ ∞ π :=
    (cd_include.comp contDiff_fst.fst).prodMk (contDiff_const.prodMk contDiff_snd)
  filter_upwards [(embed_cd.continuous.tendsto _).eventually hr,
    (hp.continuous.tendsto (0,t)).eventually (show ∀ᶠ p in 𝓝 (π (0,t)),
      (W.bundle F).Regular 3 p from hr)] with q hq hq'
  have hg := hq'.fullPoly_smooth q.1.2
  constructor
  · simpa only [Function.comp_def,frame3_bundle] using hq.basis_smooth.comp q embed_cd.contDiffAt
  · simpa only [frame3_bundle] using inversePair_iff.mpr hq.invertible
  · simpa only [Function.comp_def,raw_bundle] using hq.full_smooth.comp q embed_cd.contDiffAt
  simpa only [Function.comp_def,blocks_bundle] using hg.comp q (f := embed) embed_cd.contDiffAt

theorem taylor : ∀ᶠ C : ℝ in atTop, ∀ᶠ q in approach,
    ∀ x ∈ Icc W.a W.b, ‖W.raw (F q.1) q.2 x - W.blocks (F q.1) q.2 x‖ ≤ C*q.2^4 := by
  let H := fun z : ℝ × ℝ => fun e => W.raw (F z.1) e z.2
  let K := ({0} : Set ℝ) ×ˢ Icc W.a W.b
  have hk : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hd (z) (hz : z ∈ K) :
      ∀ᶠ p in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ (Function.uncurry H) p := by
    rcases z with ⟨r,x⟩
    obtain ⟨(rfl : r = 0),hx⟩ := hz
    let f := fun p : (ℝ × ℝ) × ℝ => ((p.1.1,p.2),p.1.2)
    have hc : ContDiff ℝ ∞ f := by unfold f; fun_prop
    filter_upwards [(hc.continuous.tendsto ((0,x),0)).eventually (h.local_data hx)] with p hp
    exact hp.exact_cd.comp p (f := f) hc.contDiffAt
  filter_upwards [uniform_taylor hk hd 3] with C hh
  obtain ⟨r,hr,hh'⟩ := ((show Small fun r => 0 < r from self_mem_nhdsWithin).and hh).exists
  have hl : Tendsto Prod.fst approach (𝓝 (0:ℝ)) := continuousAt_fst.tendsto.mono_left approach_le
  filter_upwards [step_pos,hl.eventually (ball_mem_nhds _ hr),
    (step_limit.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hr)] with q he hq hl x hx
  have hp : (q.1,x) ∈ ball ((0:ℝ),x) r := by
    rw [mem_ball,Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hq,hr⟩
  simpa only [H,blocks,show (3:ℕ)+1 = 4 by rfl] using hh' (0,x) ⟨rfl,hx⟩ _ hp q.2 ⟨he,hl⟩

end Family

end Window
end ReturnLaws
