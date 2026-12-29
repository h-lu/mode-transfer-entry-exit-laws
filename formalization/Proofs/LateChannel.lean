module

public import Statement
public import Proofs.LateSecant

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## An upper bound on logarithmic drift and comparison with the positive branch -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}

theorem Shape.steep (h : G.Shape S r) (hH : 0 < H) :
    ∀ᶠ x in 𝓝[>] S.D.P.b, H * G.branch S x < deriv (G.branch S) x := by
  obtain ⟨U,hU⟩ := h.profile
  obtain ⟨C,hC,hv⟩ := hU.bounds
  have hl := (continuousAt_const (y := C*H*C)).mul
    ((continuousAt_id (x := S.D.P.b)).sub (continuousAt_const (y := S.D.P.b)))
  have hh := hl.eventually (gt_mem_nhds (by simp :
    C*H*C * (S.D.P.b - S.D.P.b) < 1))
  filter_upwards [hv,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x he hh' hx
  have hp := sub_pos.mpr (show S.D.P.b < x from hx)
  have hpow : (x-S.D.P.b)^S.power =
      (x-S.D.P.b)*(x-S.D.P.b)^(S.power-1) := by
    rw [Real.rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne']
  change C*H*C*(x-S.D.P.b) < 1 at hh'
  apply lt_of_mul_lt_mul_left _ hC.le
  apply lt_of_lt_of_le _ he.2.2.1
  calc
    _ ≤ C * (H * (C*(x-S.D.P.b)^S.power)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.1.2.2 hH.le) hC.le
    _ = C*H*C*(x-S.D.P.b)*(x-S.D.P.b)^(S.power-1) := by rw [hpow]; ring
    _ < _ := mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hp _) hh'

structure Channel (G : Graph s) (S : Shot s) (r T H : ℝ) : Prop where
  strip : G.Strip S r T
  pos : 0 < H
  cross : ∀ x ∈ Ioc S.D.P.b (S.D.X T), H*G.branch S x < deriv (G.branch S) x
  columns : ∀ x ∈ Icc S.left (S.D.X T), ∀ᶠ y in 𝓝 x, G.Column S r y
  continuous : ∀ x ∈ Icc S.left (S.D.X T), ContinuousAt (G.branch S) x
  lam : ∀ x ∈ Icc S.left (S.D.X T), ContDiffAt ℝ 2 S.D.P.lam x

namespace Channel
variable (h : G.Channel S r T H)
include h

theorem stage : S.Stage := h.strip.stage
theorem left : S.left < S.D.P.b := h.stage.left_mem.2
theorem right : S.D.P.b < S.D.X T := h.strip.right
theorem total : S.left < S.D.X T := h.left.trans h.right
theorem column (hx : x ∈ Icc S.left (S.D.X T)) : G.Column S r x := (h.columns _ hx).self_of_nhds
theorem upper : S.D.X T ≤ S.right :=
  (h.stage.span (h.strip.time (right_mem_Icc.mpr h.strip.pos.le))).2
theorem coord (ht : t ∈ Icc 0 T) : S.D.X t ∈ Icc S.D.P.b (S.D.X T) := h.strip.coord ht
theorem span (ht : t ∈ Icc 0 T) : S.left < S.D.X t := h.left.trans_le (h.coord ht).1

end Channel

/-- The remainder after removing the complete frozen scalar field. -/
def drift (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  deriv (S.m e d) x - G.f S 0 x (S.m e d x)/e

structure Traverse (G : Graph s) (S : Shot s) (r T H e d t : ℝ) : Prop where
  channel : G.Channel S r T H
  time : t ∈ Icc 0 T
  eps : 0 < e
  regular : ∀ x ∈ Icc S.left (S.D.X t), ContDiffAt ℝ 1 (S.m e d) x
  bounded : ∀ x ∈ Icc S.left (S.D.X t), S.m e d x ∈ Ioo 0 r
  above : G.branch S (S.D.X t) < S.m e d (S.D.X t)
  error : ∀ x ∈ Icc S.left (S.D.X t), |G.drift S e d x| ≤ H*S.m e d x
  linear : ∀ x ∈ Icc S.left (S.D.X t),
    |G.drift S e d x - first (G.f S) x (S.m e d x)| ≤ H*e

namespace Traverse
variable (h : G.Traverse S r T H e d t)
include h

theorem span : S.left < S.D.X t := h.channel.span h.time
theorem upto : S.D.X t ∈ Icc S.D.P.b (S.D.X T) := h.channel.coord h.time
theorem within : Icc S.left (S.D.X t) ⊆ Icc S.left (S.D.X T) := Icc_subset_Icc_right h.upto.2

theorem diff (hx : x ∈ Icc S.left (S.D.X t)) :
    DifferentiableAt ℝ (S.m e d) x := (h.regular x hx).differentiableAt one_ne_zero

theorem barrier (hx : x ∈ Icc S.left (S.D.X t)) : G.branch S x < S.m e d x := by
  have hh := h.channel
  rcases le_or_gt x S.D.P.b with hl|hl
  · rw [branch_zero G S hl]; exact (h.bounded _ hx).1
  have hi : Icc S.D.P.b (S.D.X t) ⊆ Icc S.left (S.D.X t) := Icc_subset_Icc_left hh.left.le
  have hu : Icc S.D.P.b (S.D.X t) ⊆ Icc S.D.P.b (S.D.X T) := Icc_subset_Icc_right h.upto.2
  have hc : ContinuousOn (S.m e d - G.branch S) (Icc S.D.P.b (S.D.X t)) :=
    (show ContinuousOn (S.m e d) _ from fun _ hz =>
      (h.diff (hi hz)).continuousAt.continuousWithinAt).sub (hh.strip.cont.mono hu)
  have ha : 0 < (S.m e d - G.branch S) S.D.P.b := by
    rw [Pi.sub_apply,branch_zero G S le_rfl,sub_zero]
    exact (h.bounded _ (hi (left_mem_Icc.mpr h.upto.1))).1
  have hb := sub_pos.mpr h.above
  apply sub_pos.mp
  apply terminal_barrier hc ha hb _ x ⟨hl.le,hx.2⟩
  intro y hy hv
  have hy' : y ∈ Ioc S.D.P.b (S.D.X T) := ⟨hy.1,hy.2.le.trans h.upto.2⟩
  have hm := hi (Ioo_subset_Icc_self hy)
  have hd := (h.diff hm).hasDerivAt.sub
    ((hh.strip.smooth _ hy').differentiableAt one_ne_zero).hasDerivAt
  refine ⟨_,?_,hd⟩
  have hp : S.m e d y ≤ G.branch S y := sub_nonpos.mp hv
  have hn := hh.column (h.within hm)
  have hf : G.f S 0 y (S.m e d y) ≤ 0 := by
    rcases hp.eq_or_lt with he|he
    · rw [he,hn.vanishes]
    exact (hn.below (h.bounded _ hm).1 he).le
  have herr := (abs_le.mp (h.error _ hm)).2
  unfold drift at herr
  have hv' := div_nonpos_of_nonpos_of_nonneg hf h.eps.le
  have ht := hh.cross y hy'
  linarith only [herr,hv',ht,mul_le_mul_of_nonneg_left hp hh.pos.le]

theorem force (hx : x ∈ Icc S.left (S.D.X t)) : 0 < G.f S 0 x (S.m e d x) :=
  (h.channel.column (h.within hx)).above (h.bounded _ hx).2.le (h.barrier hx)

end Traverse
end Graph
end ReturnLaws
