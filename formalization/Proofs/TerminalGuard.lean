module

public import Statement
public import Proofs.TerminalContraction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## No scalar turnaround while the terminal test stays in the unit interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}
open EndFrame
namespace EndBox
variable (h : R.EndBox i δ e χ c M)
include h

theorem stay (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hp : (D i).proj (Y (D i).u) = (D i).proj (((D i).incoming δ e).y (D i).u))
    (hc : ∀ x ∈ Icc (D i).u b, |(D i).component e χ Y x| < 1)
    (hx : x ∈ Icc (D i).u b) : ‖(D i).profile e χ Y x‖ ≤ 2 := by
  have hz := h.initial_eq hp
  have ha : ‖(D i).profile e χ Y (D i).u‖ < 2 := by
    apply (h.side.profile_size h.side.u_mem).trans_lt
    have hm := le_mul_of_one_le_left
      (norm_nonneg ((D i).profile e χ ((D i).remainderCol Y) (D i).u)) h.frame.size
    linarith only [hm,hz,hc _ (left_mem_Icc.mpr hb.1)]
  by_contra! ht
  have hv := Icc_subset_Icc_right hb.2 hx
  have hh := ((h.side.profile_cont e χ hf.fast_cont).mono (Icc_subset_Icc_right hv.2)).norm
  obtain ⟨t,ht',heq,hl⟩ := first_equality hx.1 hh ha ht.le
  have hs : t ∈ Icc (D i).u b := ⟨ht'.1.le,ht'.2.trans hx.2⟩
  have hr := Icc_subset_Icc_right hb.2 hs
  have hg : ∀ s ∈ Icc (D i).u t, ‖(D i).profile e χ Y s‖ ≤ 2 := by
    intro s hu
    rcases hu.2.eq_or_lt with he|he
    · subst s; exact heq.le
    exact (hl _ ⟨hu.1,he⟩).le
  have hn := h.band_two hr (hf.restrict (Icc_subset_Icc_right hr.2)) hw hg
  have hm := hn.estimate (right_mem_Icc.mpr ht'.1.le)
  change ‖(D i).profile e χ Y t‖ = 2 at heq
  linarith only [heq,hm,h.loss,hc t hs,hz]

theorem back (hb : b ∈ Icc (D i).u (D i).v)
    (hf : R.Segment i e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hp : (D i).proj (Y (D i).u) = (D i).proj (((D i).incoming δ e).y (D i).u))
    (hc : ∀ x ∈ Icc (D i).u b, |(D i).component e χ Y x| < 1)
    (hx : x ∈ Icc (D i).u b) (hσ : |σ| = 1)
    (hz : σ * (D i).component e χ Y b ≤ 0) :
    σ * (D i).component e χ Y x ≤ 1/8 := by
  have hn := h.band_two hb (hf.restrict (Icc_subset_Icc_right hb.2)) hw
    (fun _ hu => h.stay hb hf hw hp hc hu)
  have hm := hn.backward hx hσ le_rfl hz
  have hl := h.loss
  unfold EndFrame.loss at hl
  linarith only [hm,hl,(h.frame.loss_bound h.priced).2]

theorem row_cont {z : ℝ → ℝ → Vec n} (hz : Continuous (Function.uncurry z)) :
    ContinuousOn (Function.uncurry fun r => (D i).component e χ (z r))
      (univ ×ˢ Icc (D i).u (D i).v) := by
  have hi : ContinuousOn ((D i).inverseWeight e χ) (Icc (D i).u (D i).v) :=
    fun _ ht => (h.side.inverse_deriv ht).continuousWithinAt
  have hr : ContinuousOn (D i).l (Icc (D i).u (D i).v) :=
    fun _ ht => (h.side.entry.row.at_point (h.side.entry.finish ht)).continuousAt.continuousWithinAt
  have hs : MapsTo (@Prod.snd ℝ ℝ) (univ ×ˢ Icc (D i).u (D i).v) (Icc (D i).u (D i).v) :=
    fun _ ht => ht.2
  exact (hi.comp continuous_snd.continuousOn hs).mul
    ((hr.comp continuous_snd.continuousOn hs).clm_apply hz.continuousOn)

theorem solve :
    ∃ Z, (D i).Mixed δ e χ Z := by
  let P := D i
  let q := P.proj ((P.incoming δ e).y P.u)
  let z := fun r : ℝ => q + (P.weight e χ P.u*r) • P.r P.u
  have hc : Continuous z := continuous_const.add ((continuous_const.mul continuous_id).smul
    continuous_const)
  have hj : P.l P.u q = 0 := h.side.at_complement h.side.u_mem _
  have hk (r : ℝ) : P.l P.u (z r) = P.weight e χ P.u*r := by
    have hl : P.l P.u (P.r P.u) = 1 := (h.side.spectral h.side.u_mem).2.1.2.2
    unfold z
    rw [map_add,hj,zero_add,map_smul,hl,smul_eq_mul,mul_one]
  obtain ⟨W,Y,_,hy,hh⟩ := R.launch i h.step P.u P.v ((P.incoming δ e).w P.u) z hc
  let p := fun r => P.component e χ (Y r)
  have ht (r) : p r P.u = r := by
    unfold p Passage.component
    rw [(hh r).2.1,hk,reciprocal,inv_mul_cancel_left₀ (P.weight_pos ..).ne']
  have hp (r) : P.proj (Y r P.u) = q := by
    rw [(hh r).2.1,proj,hk]
    exact add_sub_cancel_right _ _
  have hg : Shooting.Guard p P.u P.v := by
    intro r b hb hu x hx σ hσ hz
    exact h.back hb (hh r).2.2 (hh r).1 (hp r) hu hx hσ hz
  obtain ⟨r,hr,h₀⟩ := Shooting.zero h.side.uv.le (h.row_cont hy) ht hg
  have hs := hh r
  have he : P.l P.v (Y r P.v) = 0 :=
    (mul_eq_zero.mp hr).resolve_left (P.inverse_pos ..).ne'
  refine ⟨(W r,Y r),h.mixed hs.2.2 hs.1 (hp r) he ?_⟩
  intro x hx
  exact (h.weight_le hx (h.stay h.side.v_mem hs.2.2 hs.1 (hp r) h₀ hx)).trans_eq (mul_comm ..)

end EndBox

end Plant
end Passage
end ReturnLaws
