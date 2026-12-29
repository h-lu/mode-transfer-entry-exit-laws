module

public import Statement
public import Proofs.LateBuild

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A positive clock rate on a compact tube around the entire shooting interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

abbrev Domain (s : ℕ) := ℝ × Vec s × ℝ
def rate (P : Timer s) (z : Domain s) := P.k z.1 z.2.1 z.2.2

structure Tube (P : Timer s) (a b r K : ℝ) : Prop where
  radius : 0 < r
  large : 1 ≤ K
  smooth : SmoothNear P.rate (Feedback.region s a b r)
  positive : ∀ z ∈ Feedback.region s a b r, 0 < P.rate z
  bound : ∀ z ∈ Feedback.region s a b r, ‖fderiv ℝ P.rate z‖ ≤ K

theorem tube (hab : a ≤ b) (h : SmoothNear P.rate (Icc a b ×ˢ {0} ×ˢ {0}))
    (hp : ∀ x ∈ Icc a b, 0 < P.k x 0 0) :
    ∃ u > 0, ∃ r K, P.Tube (a-u) (b+u) r K := by
  let W := {z | ContDiffAt ℝ ∞ P.rate z ∧ 0 < P.rate z}
  have hw : Icc a b ×ˢ {(0:Vec s)} ×ˢ {(0:ℝ)} ⊆ _root_.interior W := by
    rintro ⟨x,y,e⟩ ⟨hx,hy,he⟩
    obtain rfl : y = 0 := hy
    obtain rfl : e = 0 := he
    have hi := h.eventually (x := (x,0,0)) ⟨hx,rfl,rfl⟩
    have hj := hi.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds (show 0 < P.rate (x,0,0) from hp x hx))
    exact mem_interior_iff_mem_nhds.mpr (hi.and hj)
  obtain ⟨V,W',hV,hW,hv,hw',hh⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton.prod isCompact_singleton) isOpen_interior hw
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hW.mem_nhds (hw' (show (0:Vec s × ℝ) ∈ {0} ×ˢ {0} from ⟨rfl,rfl⟩)))
  obtain ⟨l,hl,hl'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (hv (left_mem_Icc.mpr hab)))
  obtain ⟨q,hq,hq'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (hv (right_mem_Icc.mpr hab)))
  rw [Real.closedBall_eq_Icc] at hl' hq'
  let u := min l q
  have hs : Icc (a-u) (b+u) ⊆ V := by
    intro x hx
    rcases le_total x a with h₁|h₁
    · exact hl' ⟨(sub_le_sub_left (min_le_left _ _) _).trans hx.1,
        h₁.trans (le_add_of_nonneg_right hl.le)⟩
    rcases le_total x b with h₂|h₂
    · exact hv ⟨h₁,h₂⟩
    exact hq' ⟨(sub_le_self _ hq.le).trans h₂,hx.2.trans (add_le_add_right (min_le_right _ _) _)⟩
  have hi : Feedback.region s (a-u) (b+u) r ⊆ _root_.interior W := by
    rintro ⟨x,y,e⟩ ⟨hx,hy,he⟩
    refine hh ⟨hs hx,hr' ?_⟩
    change (y,e) ∈ Metric.closedBall (0:Vec s × ℝ) r
    rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff]
    exact ⟨by simpa using hy,by simpa [abs_of_nonneg he.1] using he.2⟩
  have hu : SmoothNear P.rate (Feedback.region s (a-u) (b+u) r) :=
    ⟨_,isOpen_interior,hi,fun _ hx => (show _ ∧ _ from interior_subset hx).1.contDiffWithinAt⟩
  have hc : ContinuousOn (fderiv ℝ P.rate) (Feedback.region s (a-u) (b+u) r) :=
    fun _ hx => ((hu.at_point hx).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod
    ((isCompact_closedBall (0:Vec s) r).prod isCompact_Icc)).exists_bound_of_continuousOn hc
  exact ⟨u,lt_min hl hq,r,max 1 K,hr,le_max_left _ _,hu,
    fun _ hx => (show _ ∧ _ from interior_subset (hi hx)).2,
    fun _ hx => (hK _ hx).trans (le_max_right _ _)⟩


namespace Tube
variable (h : P.Tube a b r K)
include h

theorem pos : 0 < K := zero_lt_one.trans_le h.large

theorem lip {z w : Domain s} (hz : z ∈ Feedback.region s a b r)
    (hw : w ∈ Feedback.region s a b r) :
    |P.rate z - P.rate w| ≤ K*‖z-w‖ := by
  rw [← Real.norm_eq_abs]
  have hc : Convex ℝ (Feedback.region s a b r) :=
    (convex_Icc _ _).prod ((convex_closedBall _ _).prod (convex_Icc _ _))
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx => (h.smooth.at_point hx).differentiableAt (by simp)) h.bound hw hz

theorem vary (hx : x ∈ Icc a b) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (he : e ∈ Icc 0 r) :
    |P.k x v e - P.k x w e| ≤ K*‖v-w‖ := by
  have hh := h.lip (z := (x,v,e)) (w := (x,w,e))
    ⟨hx,by simpa using hv,he⟩ ⟨hx,by simpa using hw,he⟩
  simpa [rate,Prod.norm_def] using hh

theorem mono {a' b' : ℝ} (hi : Icc a' b' ⊆ Icc a b) : P.Tube a' b' r K := by
  have hs : Feedback.region s a' b' r ⊆ Feedback.region s a b r := fun _ hx => ⟨hi hx.1,hx.2⟩
  exact ⟨h.radius,h.large,h.smooth.mono hs,fun _ hx => h.positive _ (hs hx),
    fun _ hx => h.bound _ (hs hx)⟩
end Tube

theorem Regular.tubes (h : P.Regular D fromU) (hd : D.Admissible fromU) :
    ∃ r > 0, ∃ K ≥ 1, Outer D fromU fun S => S.δ ≤ r ∧ P.Tube S.start S.right r K := by
  let a := if fromU then D.P.u else D.P.b
  have ha : a ≤ D.P.b := by unfold a; split; exacts [hd.regular.span.1.le,le_rfl]
  obtain ⟨u,hu,r,K,hp⟩ := tube (P := P) ha h.1 h.2
  obtain ⟨v,hv,hg⟩ := hd.localN
  refine ⟨r,hp.radius,K,hp.large,?_⟩
  filter_upwards [ScaleLimit.pos,hd.regular.coordinates,hd.inside hu,hd.inside hv] with T ht hc hi hh
  refine ⟨hc,hg.mono (hh.trans Ioo_subset_Icc_self),?_⟩
  filter_upwards [ScaleLimit.id_zero.eventually (gt_mem_nhds hp.radius)] with δ hδ
  have he := (neg_lt_self ht).le
  have hl := hc.2.2.2.1.monotoneOn (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  have hs : (if fromU then D.P.u else D.X (-T)) ≥ a-u := by
    unfold a
    split
    · exact sub_le_self _ hu.le
    exact (hi (left_mem_Icc.mpr hl)).1.le
  exact ⟨hδ.le,hp.mono (Icc_subset_Icc hs (hi (right_mem_Icc.mpr hl)).2.le)⟩

end Timer
end ReturnLaws
