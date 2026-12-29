module

public import Statement
public import Proofs.LateScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Joint local information before choosing either shooting section -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}

structure Germ (G : Graph s) (S : Shot s) : Prop where
  admissible : S.D.Admissible S.fromU
  packet : ∃ C > 0, ∃ J > 0, ∀ᶠ w in slab (S.D.P.b,(0:ℝ)), G.Packet S w C J
  leading : G.coeff S 0 S.D.P.b 0 = S.D.c
  tangent : ∀ᶠ x in 𝓝 S.D.P.b, G.tangentY 0 x 0 = S.D.r₀ x

theorem cover_germ (h : S.D.Admissible S.fromU) (hy : S.D.Chart (order S.D) Y) :
    (cover S Y).Germ S := by
  refine ⟨h,packet h hy,leading h hy,?_⟩
  have hh := deviation_equation h hy
  have hp := h.order
  rw [show S.D.p+1 = S.D.p-1+1+1 by omega] at hh
  have ht : Tendsto (fun x => (x,(0:ℝ))) (𝓝 S.D.P.b) (𝓝 (S.D.P.b,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hv := (frozen_smooth h).continuousAt.tendsto.comp ht
  rw [frozen_center] at hv
  filter_upwards [ht.eventually (deviation_deriv h hy),ht.eventually hh.derivative,
    hh.next.axis,hv.eventually (hy.smooth.eventually (by simp))] with x hx hd hz hw
  dsimp only [Function.comp_def] at *
  rw [hz,zero_smul,zero_add,hx] at hd
  rw [tangentY,(cover_m (S := S) (e := 0) (x := x) (m := 0)
    (hw.differentiableAt (by simp [order]))).deriv]
  exact sub_eq_zero.mp hd

namespace Germ
variable (h : G.Germ S)
include h

theorem recast (T δ : ℝ) : G.Germ ⟨S.D,S.fromU,T,δ⟩ := by
  obtain ⟨C,hC,J,hJ,hp⟩ := h.packet
  refine ⟨h.admissible,⟨C,hC,J,hJ,?_⟩,h.leading,h.tangent⟩
  filter_upwards [hp] with w hw
  exact ⟨hw.graph,hw.coeff,hw.field,hw.rate,hw.tangent,
    hw.site.bounded,hw.site.smooth,hw.site.coeff,hw.site.invariant⟩

theorem graph : ContDiffAt ℝ 2 (slice G.Y 0) (S.D.P.b,0) := by
  obtain ⟨_,_,_,_,hp⟩ := h.packet
  exact (slab_at hp).site.smooth

theorem coefficient : ContDiffAt ℝ 3 (slice (G.coeff S) 0) (S.D.P.b,0) := by
  obtain ⟨_,_,_,_,hp⟩ := h.packet
  exact (slab_at hp).site.coeff

theorem invariant : ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), G.Invariant S 0 z.1 z.2 := by
  obtain ⟨_,_,_,_,hp⟩ := h.packet
  exact (slab_zero hp).mono fun _ hw => hw.site.invariant.self_of_nhds

theorem axis : ∀ᶠ x in 𝓝 S.D.P.b, G.Y 0 x 0 = 0 := by
  have ht : Tendsto (fun x => (x,(0:ℝ))) (𝓝 S.D.P.b) (𝓝 (S.D.P.b,0)) :=
    continuousAt_id.prodMk continuousAt_const
  exact (ht.eventually h.invariant).mono fun _ hi => hi.1


theorem patches :
    ∃ ρ C J, ∃ u > 0, Small fun R => ∀ T δ : ℝ,
      Icc (S.D.X (-T)) (S.D.X T) ⊆ Icc (S.D.P.b-u) (S.D.P.b+u) →
      G.Patch ⟨S.D,S.fromU,T,δ⟩ R ρ C J := by
  obtain ⟨C,hC,J,hJ,hh⟩ := h.packet
  obtain ⟨u,hu,r,hr,ρ,hρ,hp⟩ := slab_rectangle hh
  refine ⟨ρ,C,J,u,hu,?_⟩
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds hr)] with R hR hs
  intro T δ ht
  refine ⟨hR,hρ,hC,hJ,h.leading,?_⟩
  intro x hx m hm e he
  obtain ⟨ha,hb,hf,hg,ht',hz⟩ := hp x (ht hx) m
    (Icc_subset_Icc (neg_le_neg hs.le) hs.le hm) e he
  exact ⟨ha,hb,hf,hg,ht',hz.bounded,hz.smooth,hz.coeff,hz.invariant⟩

theorem preparation : Small fun R => Shot.Outer S.D S.fromU fun P =>
    2*P.δ < R ∧ ∃ r K L H ρ B J, G.Prepared P r K L H R ρ B J := by
  obtain ⟨w,r,K,L,C,hr⟩ := h.admissible.region
  obtain ⟨ρ,B,J,u,hu,hp⟩ := h.patches
  have hi := h.admissible.near (Q := fun x => x ∈ Icc (S.D.P.b-u) (S.D.P.b+u))
    (eventually_mem_set.mpr (Icc_mem_nhds (by linarith) (by linarith)))
  filter_upwards [hp,ScaleLimit.pos] with R hp' hR
  filter_upwards [Shot.bases hr,hi] with T ht hi'
  refine ⟨ht.1,ht.2.1,?_⟩
  have hs : Icc (S.D.X (-T)) (S.D.X T) ⊆ Icc (S.D.P.b-u) (S.D.P.b+u) := fun _ hx => hi' _ hx
  have hu' (a : ℝ) : Tendsto (fun δ => a*δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ScaleLimit.id_zero.const_mul a
  filter_upwards [ht.2.2,(hu' K).eventually (gt_mem_nhds hR),small_gain K hr.ctrl.pos,
    (hu' 2).eventually (gt_mem_nhds hR)] with δ hδ hδ' hg hδ''
  obtain ⟨Q,Z,hz⟩ := hδ
  exact ⟨hδ'',r,K,L,_,ρ,B,J,hz.equipped,hp' T δ hs,hδ',hg⟩

end Germ

theorem exist_germ (h : D.Admissible fromU) :
    ∃ G : Graph s, G.Germ ⟨D,fromU,0,0⟩ := by
  obtain ⟨Y,hy⟩ := h.chart (order D) (by unfold order; omega)
  exact ⟨_,cover_germ (Y := Y) h hy⟩

end Graph
end ReturnLaws

