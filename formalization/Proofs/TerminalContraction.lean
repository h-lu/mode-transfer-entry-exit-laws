module

public import Statement
public import Proofs.TerminalNonlinear

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The terminal zero test controls the whole path by its initial complement -/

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

theorem absorb {f : ℝ → Vec n} (hc : ContinuousOn Y (Icc (D i).u (D i).v))
    (hb : ∀ U, (∀ x ∈ Icc (D i).u (D i).v, ‖(D i).profile e χ Y x‖ ≤ U) →
      (D i).BandRun γ e χ (D i).v M (price M e) U Y f)
    (ht : (D i).l (D i).v (Y (D i).v) = 0) (hx : x ∈ Icc (D i).u (D i).v) :
    ‖(D i).profile e χ Y x‖ ≤
      2*(M*‖(D i).profile e χ ((D i).remainderCol Y) (D i).u‖) := by
  obtain ⟨t,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ (h.side.profile_cont e χ hc).norm
  have hz := hb ‖(D i).profile e χ Y t‖ (fun _ hu => hm hu)
  have hw := hz.estimate hs
  rw [Passage.component,ht,mul_zero,abs_zero,zero_add] at hw
  apply (show ‖(D i).profile e χ Y x‖ ≤ ‖(D i).profile e χ Y t‖ from hm hx).trans
  linarith only [hw,mul_le_mul_of_nonneg_right h.loss hz.bound,hz.bound]

theorem initial_eq (hp : (D i).proj (Y (D i).u) =
    (D i).proj (((D i).incoming δ e).y (D i).u)) :
    M*‖(D i).profile e χ ((D i).remainderCol Y) (D i).u‖ ≤ 1/8 := by
  have hi := h.initial
  rw [profile_norm] at hi ⊢
  change M*((D i).inverseWeight e χ (D i).u * ‖(D i).proj (Y (D i).u)‖) ≤ _
  rw [hp]
  exact hi

theorem controlled (hf : R.Segment i e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (ht : (D i).l (D i).v (Y (D i).v) = 0)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ 2*c)
    (hx : x ∈ Icc (D i).u (D i).v) :
    ‖(D i).profile e χ Y x‖ ≤ 2*(M*‖(D i).profile e χ ((D i).remainderCol Y) (D i).u‖) :=
  h.absorb hf.fast_cont (fun _ hu => h.band h.side.v_mem hf hw hy hu) ht hx

theorem mixed (hf : R.Segment i e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hp : (D i).proj (Y (D i).u) = (D i).proj (((D i).incoming δ e).y (D i).u))
    (ht : (D i).l (D i).v (Y (D i).v) = 0)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ 2*c) :
    (D i).Mixed δ e χ (W,Y) := by
  have h₁ (x) (hx : x ∈ Icc (D i).u (D i).v) : ‖(D i).profile e χ Y x‖ ≤ 1 := by
    linarith only [h.controlled hf hw ht hy hx,h.initial_eq hp]
  have hn (t) (ht : t ∈ Icc (D i).u (D i).v) :=
    h.near h.side.v_mem hf hw (fun x hx => (h₁ x hx).trans one_le_two) ht
  exact ⟨(segment_iff h.mem h.epsilon (h.subset h.side.v_mem) hn).mp hf,hw,hp,ht,
    fun x hx => ((D i).profile_iff e χ Y x).mp (h₁ x hx)⟩

theorem upgrade (hf : (D i).Straight e (D i).u (D i).v W Y)
    (hw : W (D i).u = ((D i).incoming δ e).w (D i).u)
    (hp : (D i).proj (Y (D i).u) = (D i).proj (((D i).incoming δ e).y (D i).u))
    (ht : (D i).l (D i).v (Y (D i).v) = 0)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ 2*c) :
    (D i).Mixed δ e χ (W,Y) := by
  apply h.mixed _ hw hp ht hy
  apply competitor h.field h.mem h.epsilon h.side.uv.le (h.subset h.side.v_mem)
    h.frame.width hy ((h.twice.trans h.room).trans_lt h.margin) _ hf
  rw [hw]
  exact (add_le_add h.slow h.term).trans_lt (by linarith only [h.margin])

theorem left {Z : EntryPath n d} (hz : (D i).Mixed δ e χ Z) :
    ‖Z.2 (D i).u‖ ≤ 2*M*‖(D i).proj (((D i).incoming δ e).y (D i).u)‖ := by
  obtain ⟨hf,hw,hp,ht,hy⟩ := hz
  have hc : c ≤ 2*c := by linarith only [h.tag]
  have hh := h.controlled (h.segment hf hw hy) hw ht
    (fun _ hx => ((hy _ hx).trans (h.weight _ hx)).trans hc) h.side.u_mem
  rw [profile_norm,profile_norm] at hh
  rw [← hp]
  apply (mul_le_mul_iff_right₀ ((D i).inverse_pos e χ (D i).u)).mp
  exact hh.trans_eq (by change _ = _ * (2*M*‖(D i).remainderCol Z.2 (D i).u‖); ring)

theorem unique {Z Z' : EntryPath n d} (hz : (D i).Mixed δ e χ Z)
    (hz' : (D i).Mixed δ e χ Z') :
    EqOn Z.1 Z'.1 (Icc (D i).u (D i).v) ∧ EqOn Z.2 Z'.2 (Icc (D i).u (D i).v) := by
  obtain ⟨hf,hw,hp,ht,hy⟩ := hz
  obtain ⟨hg,hw',hp',ht',hy'⟩ := hz'
  have h₁ := h.segment hf hw hy
  have h₂ := h.segment hg hw' hy'
  have h₃ := hw.trans hw'.symm
  have he : (D i).remainderCol (Z.2-Z'.2) (D i).u = 0 := by
    rw [remainderCol,complement,Pi.sub_apply,map_sub,sub_smul,sub_sub_sub_comm]
    exact sub_eq_zero.mpr (hp.trans hp'.symm)
  have hb : (D i).l (D i).v ((Z.2-Z'.2) (D i).v) = 0 := by
    rw [Pi.sub_apply,map_sub,ht,ht',sub_zero]
  have hl (x) (hx : x ∈ Icc (D i).u (D i).v) :
      ‖(D i).profile e χ (Z.2-Z'.2) x‖ ≤ 0 := by
    have hh := h.absorb (h₁.fast_cont.sub h₂.fast_cont)
      (fun _ hu => h.band_diff h₁ h₂ hw h₃ hy hy' hu) hb hx
    rwa [profile_norm (Y := (D i).remainderCol _),he,norm_zero,mul_zero,mul_zero,mul_zero] at hh
  constructor
  · intro t ht
    have hh := h.apart h₁ h₂ h₃ hy' hl ht
    rw [mul_zero,Pi.sub_apply] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  intro t ht
  have hh := hl t ht
  rw [profile_norm,Pi.sub_apply] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh (inverse_pos ..)))

end EndBox

end Plant
end Passage
end ReturnLaws
