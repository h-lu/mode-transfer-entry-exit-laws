module

public import Statement
public import Proofs.MatchingResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniqueness of the extended continuation and its use in the physical chart -/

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


theorem Forward.segment (Z : R.Forward id) (i : Vec q) (δ a b : ℝ) (he : 0 < e) :
    R.Segment i e a b (Z.slow i δ e) (Z.fast i δ e) :=
  fun x _ => ⟨Z.slow_deriv i δ he x,Z.fast_deriv i δ he x⟩

def velocity (R : Plant K D γ ρ) (i : Vec q) (e x : ℝ) (u : Phase n d) :=
  (1/e) • R.pulse (point D i x e u.1,u.2)

theorem velocity_lip (R : Plant K D γ ρ) (i : Vec q) (e : ℝ) :
    ∃ L, ∀ x, LipschitzWith L (R.velocity i e x) := by
  obtain ⟨M,hM⟩ := R.pulse_lip
  let T := (1/e) • ContinuousLinearMap.id ℝ (Phase n d)
  refine ⟨‖T‖₊*(M*1),fun x => ?_⟩
  apply T.lipschitzWith.comp
    (g := fun u : Phase n d => R.pulse (point D i x e u.1,u.2))
  refine hM.comp (g := fun u : Phase n d => (point D i x e u.1,u.2)) ?_
  apply LipschitzWith.mk_one
  intro u w
  simp only [Prod.dist_eq,point,dist_self,max_eq_right dist_nonneg,le_refl]

theorem Segment.velocity_eq (h : R.Segment i e a b W Y)
    (he : 0 < e) (ht : t ∈ Icc a b) :
    HasDerivAt (fun x => (W x,Y x)) (R.velocity i e t (W t,Y t)) t := by
  have hu := h t ht
  apply (hu.1.prodMk hu.2).congr_deriv
  apply Prod.ext
  · let z := (point D i t e (W t),Y t)
    change _ = (1/e) • (e • (R.φ (input z.1 z.2)).2.1 - e • (R.φ (input z.1 0)).2.1)
    rw [← smul_sub,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
    rfl
  rfl

theorem Segment.unique (h : R.Segment i e a b W Y) (h' : R.Segment i e a b W' Y')
    (he : 0 < e) (hw : W a = W' a) (hy : Y a = Y' a) (ht : t ∈ Icc a b) :
    W t = W' t ∧ Y t = Y' t := by
  obtain ⟨M,hM⟩ := R.velocity_lip i e
  have hs : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hh := ReturnLaws.Flow.ivp_unique (f := fun t => (W t,Y t))
    (g := fun t => (W' t,Y' t)) hM (Prod.ext hw hy)
    (fun _ hu => h.velocity_eq he (hs hu)) (fun _ hu => h'.velocity_eq he (hs hu))
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

namespace Gauge.Walk.Recognized
variable {Z : R.Forward id} (h : Recognized Z i δ e)
include h

theorem enters (hi : i ∈ K) : Enters (Z.fast i δ e) (D i).a δ :=
  enters_congr (R.base.entry i hi).au h.2.2.1 h.2.2.2.2.2.symm

theorem inside : Inside (Z.fast i δ e) δ (D i).a (D i).u := by
  intro x hx
  rw [← h.2.2.2.2.2 (Ioc_subset_Icc_self hx)]
  exact h.2.2.2.1 _ hx

theorem continue_motion (hi : i ∈ K) (hb : b ∈ Icc (D i).u (D i).v)
    (hn : ∀ x ∈ Icc (D i).u b, Z.line i δ e x ∈ (D i).nearby ρ) :
    (D i).Motion ρ δ e b (Z.slow i δ e) (Z.fast i δ e) := by
  refine Z.motion hi δ h.1.eps ⟨(R.base.entry i hi).au.le.trans hb.1,hb.2⟩ ?_
  intro t ht
  rcases le_total t (D i).u with hh|hh
  · exact h.1.tube _ ⟨ht.1,hh⟩
  exact hn _ ⟨hh,ht.2⟩

theorem excludes (hi : i ∈ K) (hb : b ∈ Icc (D i).u (D i).v)
    (hn : ∀ x ∈ Icc (D i).u b, Z.line i δ e x ∈ (D i).nearby ρ)
    (hs : ∀ x ∈ Icc (D i).u b, ‖Z.fast i δ e x‖ < δ) :
    (D i).Excludes δ e b := by
  obtain ⟨T,hT⟩ := R.travels hi (h.continue_motion hi hb hn)
  refine ⟨⟨_,_,T⟩,hT,h.enters hi,fun x hx => ?_⟩
  rcases le_total x (D i).u with hh|hh
  · exact h.inside _ ⟨hx.1,hh⟩
  exact hs _ ⟨hh,hx.2⟩

theorem zero (hb : R.EndBox i δ e χ c M) (hc : c < δ) (hz : (D i).amp δ e χ = 0) :
    (D i).Excludes δ e (D i).v := by
  let P := D i
  let T := P.reference δ e χ
  have hu := right_mem_Icc.mpr hb.side.entry.au.le
  have he : Z.slow i δ e P.u = T.1 P.u :=
    (h.2.2.2.2.1 hu).symm.trans hb.chosen.2.1.symm
  have hy : Z.fast i δ e P.u = T.2 P.u := by
    have hl := hb.chosen.diff
    rw [hz,zero_smul,smul_zero] at hl
    exact (h.2.2.2.2.2 hu).symm.trans (sub_eq_zero.mp hl)
  have hm := hb.extends_reference
  have hf := Z.segment i δ P.u P.v hb.step
  have hv (x) (hx : x ∈ Icc P.u P.v) := hf.unique hm hb.step he hy hx
  have hr (x) (hx : x ∈ Icc P.u P.v) : ‖P.profile e χ T.2 x‖ ≤ 2 :=
    (((P.profile_iff ..).mpr (hb.chosen.2.2.2.2 _ hx))).trans one_le_two
  apply h.excludes hb.mem hb.side.v_mem
  · intro x hx
    change (Z.slow i δ e x,Z.fast i δ e x) ∈ P.nearby ρ
    rw [(hv x hx).1,(hv x hx).2]
    exact hb.near hb.side.v_mem hm hb.chosen.2.1 hr hx
  intro x hx
  rw [(hv x hx).2]
  exact ((hb.chosen.2.2.2.2 x hx).trans (hb.weight _ hx)).trans_lt hc

end Gauge.Walk.Recognized

end Plant
end Passage
end ReturnLaws
