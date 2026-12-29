module

public import Statement
public import Proofs.RankShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Compactness of both orientations of a simple leading line -/

set_option synthInstance.maxHeartbeats 180000
open Metric
variable {n : ℕ} {A : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}

theorem Leader.weaken (h : Leader A l γ) (hg : 0 ≤ γ) : Leader A l 0 :=
  ⟨h.1,fun z hz ht => (h.2 z hz ht).trans_le (sub_le_sub_left hg _)⟩

theorem Below.invertible (h : Below A 0) : A.IsInvertible := by
  apply Reduction.invertible_of_trivial_kernel
  intro x hx
  have he := Lyapunov.balance h x
  simpa [hx] using he

theorem EigenLine.rigid (h : EigenLine A l v w) (hl : Leader A l 0) (hr : A r = l • r) :
    r = w r • v := by
  apply (hl.damped h).invertible.injective
  rw [map_smul]
  simp only [damp,sub_apply,outer,ContinuousLinearMap.smulRight_apply,smul_apply,
    show (1:Op n) = ContinuousLinearMap.id ℝ (Vec n) by rfl,ContinuousLinearMap.id_apply,
    hr,h.1,h.2.2,one_smul]
  module

theorem EigenLine.pairing (h : EigenLine A l v w) (hl : Leader A l 0)
    (hr : A r = l • r) (hu : u.comp A = l • u) (hr₀ : r ≠ 0) (hu₀ : u ≠ 0) : u r ≠ 0 := by
  have hh := h.rigid hl hr
  have hn : w r ≠ 0 := by
    intro he
    exact hr₀ (by simpa [he] using hh)
  rw [hh,map_smul,smul_eq_mul]
  refine mul_ne_zero hn ?_
  intro h₀
  apply hu₀
  ext x
  obtain ⟨y,rfl⟩ := (hl.damped h).invertible.surjective x
  have he : u (A y) = l * u y := DFunLike.congr_fun hu y
  simp [damp,outer,he,h₀]


section
variable {E : Type} [TopologicalSpace E] [T2Space E] {S : Set E}
    {M : E → Op n} {g : E → ℝ}

def unitAxes (S : Set E) (M : E → Op n) (g : E → ℝ) :=
  {z : E × Vec n × Row n | z ∈ S ×ˢ sphere 0 1 ×ˢ sphere 0 1 ∧
    (M z.1 z.2.1, z.2.2.comp (M z.1)) = (g z.1 • z.2.1, g z.1 • z.2.2)}

theorem compact_unitAxes (hs : IsCompact S) (hM : ContinuousOn M S) (hg : ContinuousOn g S) :
    IsCompact (unitAxes S M g) := by
  have hh := hs.prod ((isCompact_sphere (0:Vec n) 1).prod (isCompact_sphere (0:Row n) 1))
  refine hh.of_isClosed_subset (hh.isClosed.isClosed_eq ?_ ?_) fun _ hz => hz.1
  · have hA := hM.comp (continuous_fst.continuousOn (s := S ×ˢ sphere (0:Vec n) 1 ×ˢ
      sphere (0:Row n) 1)) (fun _ hz => hz.1)
    exact (hA.clm_apply continuousOn_snd.fst).prodMk (continuousOn_snd.snd.clm_comp hA)
  · have hB := hg.comp (continuous_fst.continuousOn (s := S ×ˢ sphere (0:Vec n) 1 ×ˢ
      sphere (0:Row n) 1)) (fun _ hz => hz.1)
    exact (hB.smul continuousOn_snd.fst).prodMk (hB.smul continuousOn_snd.snd)

def unitLines (S : Set E) (M : E → Op n) (g : E → ℝ) :=
  {z : E × Vec n × Row n | z.1 ∈ S ∧ UnitLine (M z.1) (g z.1) z.2.1 z.2.2}

theorem compact_unitLines (hs : IsCompact S) (hM : ContinuousOn M S) (hg : ContinuousOn g S)
    (hl : ∀ s ∈ S, Leader (M s) (g s) 0 ∧ ∃ v w, EigenLine (M s) (g s) v w) :
    IsCompact (unitLines S M g) := by
  let F := fun z : E × Vec n × Row n => (z.1,z.2.1,(z.2.2 z.2.1)⁻¹ • z.2.2)
  have hp : ∀ z ∈ unitAxes S M g, z.2.2 z.2.1 ≠ 0 := by
    intro z hz
    obtain ⟨h,v,w,hw⟩ := hl _ hz.1.1
    apply hw.pairing h (congrArg Prod.fst hz.2) (congrArg Prod.snd hz.2)
    · exact ne_of_mem_of_not_mem hz.1.2.1 (by simp)
    · exact ne_of_mem_of_not_mem hz.1.2.2 (by simp)
  have hc : ContinuousOn F (unitAxes S M g) := continuousOn_fst.prodMk
    (continuousOn_snd.fst.prodMk (((continuousOn_snd.snd.clm_apply continuousOn_snd.fst).inv₀
      hp).smul continuousOn_snd.snd))
  have he : unitLines S M g = F '' unitAxes S M g := by
    ext ⟨s,v,w⟩
    constructor
    · rintro ⟨hs,⟨hv,hw,hp'⟩,hn⟩
      have hw₀ : w ≠ 0 := by intro h; rw [h] at hp'; simp at hp'
      have hpos := norm_pos_iff.mpr hw₀
      refine ⟨(s,v,‖w‖⁻¹ • w),⟨⟨hs,by simpa using hn,?_⟩,?_⟩,?_⟩
      · simp [norm_smul,inv_mul_cancel₀ hpos.ne']
      · apply Prod.ext hv
        change (‖w‖⁻¹ • w).comp (M s) = g s • ‖w‖⁻¹ • w
        rw [ContinuousLinearMap.smul_comp,hw,smul_comm]
      · simp [F,hp',smul_smul,mul_inv_cancel₀ hpos.ne']
    rintro ⟨z,hz,he⟩
    rw [← he]
    refine ⟨hz.1.1,⟨congrArg Prod.fst hz.2,?_,?_⟩,by simpa [F] using hz.1.2.1⟩
    · have hw : z.2.2.comp (M z.1) = g z.1 • z.2.2 := congrArg Prod.snd hz.2
      simp only [F,ContinuousLinearMap.smul_comp,hw,smul_comm (g z.1)]
    · simp [F,inv_mul_cancel₀ (hp z hz)]
  exact he.symm ▸ (compact_unitAxes hs hM hg).image_of_continuousOn hc

end
end ReturnLaws
