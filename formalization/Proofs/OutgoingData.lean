module

public import Statement
public import Proofs.OutgoingReadout

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth exit on the closed section and the entire translated past -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {a : Launch q n d} {u : Launch q n d × ℝ}

theorem lam_on (R : Plant K D γ ρ) (hi : i ∈ K) (ha : (D i).Admissible γ) :
    ContDiffOn ℝ ∞ (D i).lam (Icc (D i).u (D i).v) := by
  let P := D i
  have hc : ContDiffOn ℝ ∞ (fun t => P.l t (R.origin i t (P.r t))) (Icc P.u P.v) := by
    intro t ht
    have hp := ha.entry.finish ht
    exact ((ha.entry.row.at_point hp).clm_apply ((R.origin_cd i).contDiffAt.clm_apply
      (ha.entry.vec.at_point hp))).contDiffWithinAt
  apply hc.congr
  intro t ht
  have he := (ha.spectral ht).2.1
  dsimp only [P]
  rw [R.origin_eq hi (ha.entry.finish ht).1,he.1,map_smul,he.2.2,smul_eq_mul,mul_one]

theorem axis_cd (R : Plant K D γ ρ) (hi : i ∈ K) (ha : (D i).Admissible γ) :
    ContDiffOn ℝ ∞ (axis D i) (Icc (D i).u (D i).v) := by
  have hs : ContDiff ℝ ∞ (fun x => point D i x 0 (D i).w₀) := by unfold point; fun_prop
  intro x hx
  exact hs.contDiffAt.contDiffWithinAt.prodMk (((R.lam_on hi ha x hx).inv
    (ha.lam_pos hx).ne').prodMk (ha.entry.vec.at_point (ha.entry.finish hx)).contDiffWithinAt)

theorem duration_cd (h : R.Region r) (hδ : 0 < δ) (hs : 2*δ < r)
    (hσ : |σ| = 1) (ha : a ∈ pins K D) : ContDiffAt ℝ ∞ (R.duration r δ σ) a :=
  ((level_cd h hδ hs hσ ha).log (level_spec (h.increasing ha hσ) hδ hs).1.1.ne').mul
    contDiffAt_snd.fst

theorem Size.smooth (h : R.Size r M) (hδ : 0 < δ) (hs : 2*δ < r) (hi : i ∈ K) :
    (D i).SmoothExit δ := by
  let P := D i
  let I := Icc P.u P.v
  let a := axis D i
  intro σ hσ
  have ha := h.side i hi
  have hh (x) (hx : x ∈ I) : R.Hit r M δ i x σ := ⟨h,hδ,hs,hi,hx,hσ⟩
  let b := fun x => R.duration r δ σ (a x)
  let U := fun x => R.total r δ σ (a x)
  have hb : ContDiffOn ℝ ∞ b I := fun x hx =>
    (duration_cd h.toRegion hδ hs hσ (hh x hx).mem).comp_contDiffWithinAt x
      (R.axis_cd hi ha x hx)
  have hu : ContDiffOn ℝ ∞ U I := fun x hx =>
    (total_cd h.toRegion hδ hs hσ (hh x hx).mem).comp_contDiffWithinAt x
      (R.axis_cd hi ha x hx)
  constructor
  · apply (hb.prodMk (hu.snd.fst.prodMk hu.fst)).congr
    intro x hx
    exact Prod.ext (hh x hx).chosen.1 (Prod.ext (hh x hx).shift (hh x hx).clock)
  let J := I ×ˢ Iic (0:ℝ)
  have hm : MapsTo Prod.fst J I := fun _ hz => hz.1
  let arg := fun z : ℝ × ℝ => (a z.1,σ*Real.exp (P.lam z.1 * (b z.1+z.2)))
  have hc : ContDiffOn ℝ ∞ arg J := (R.axis_cd hi ha |>.comp contDiffOn_fst hm).prodMk
    (contDiffOn_const.mul (((R.lam_on hi ha).comp contDiffOn_fst hm).mul
      ((hb.comp contDiffOn_fst hm).add contDiffOn_snd)).exp)
  have hv : ContDiffOn ℝ ∞ (R.beam ∘ arg) J := by
    intro z hz
    have ht : b z.1 + z.2 ≤ (R.course r δ i z.1 σ).2 := add_le_of_nonpos_right hz.2
    exact (R.beam_cd ((hh _ hz.1).regular ht).valid).comp_contDiffWithinAt z (hc z hz)
  apply hv.congr
  intro z hz
  have hw := (hh _ hz.1).chosen
  change (P.out δ z.1 σ).1 ((P.out δ z.1 σ).2 + z.2) = _
  dsimp only [P]
  rw [hw.1]
  exact hw.2 (add_le_of_nonpos_right hz.2)

theorem outgoing (R : Plant K D γ ρ) (ha : ∀ i ∈ K, (D i).Admissible γ) :
    ∃ C > 0, Small fun δ => ∀ i ∈ K, let P := D i
      P.ExitData δ C ∧ P.SmoothExit δ ∧ P.FrozenIntegral δ := by
  obtain ⟨r,hr⟩ := R.region ha
  obtain ⟨M,hM⟩ := hr.size
  have hp : 0 < M := one_pos.trans_le hM.large
  refine ⟨4*M^2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (half_pos hr.pos)] with δ hδ ht i hi
  have hs : 2*δ < r := by linarith only [ht.2]
  exact ⟨hM.exit hδ hs hi le_rfl,hM.smooth hδ hs hi,hM.integral hδ hs hi⟩

end Plant
end Passage
end ReturnLaws
