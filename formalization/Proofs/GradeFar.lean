module

public import Statement
public import Proofs.GradeBoxes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform access to the gapped neighborhoods on both tails -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def Reach (k : ℕ) (L δ R : ℝ) := 1 ≤ R ∧ L^k < δ*R

theorem reach (k : ℕ) (L : ℝ) (hδ : 0 < δ) : ∀ᶠ R in atTop, Reach k L δ R := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (L^k/δ)]
    with R hR ht
  exact ⟨hR,(div_lt_iff₀' hδ).mp ht⟩

theorem Reach.pos (hr : Reach k L δ R) : 0 < R := zero_lt_one.trans_le hr.1

theorem Reach.ne (hr : Reach k L δ R) (ht : R ≤ |t|) : t ≠ 0 := abs_pos.mp (hr.pos.trans_le ht)

theorem Reach.inv (hr : Reach k L δ R) (ht : R ≤ |t|) : |t|⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (abs_nonneg _),inv_le_one_of_one_le₀ (hr.1.trans ht)⟩

theorem Reach.attenuated (hr : Reach k L δ R) (hδ : 0 < δ) (ht : R ≤ |t|)
    (G : Graded n g q) (hX : ‖X‖ ≤ L^k) : ‖G.attenuate |t|⁻¹ X‖ < δ := by
  have hz := hr.inv ht
  apply (G.attenuate_norm hz X).trans_lt
  apply (mul_le_mul_of_nonneg_left hX hz.1).trans_lt
  rw [inv_mul_eq_div,div_lt_iff₀ (hr.pos.trans_le ht)]
  exact hr.2.trans_le (mul_le_mul_of_nonneg_left ht hδ.le)

theorem far_ball (hδ : 0 < δ) (hξ : ‖ξ‖ < δ) (he : |e| < δ) (hX : ‖X‖ < δ) :
    (σ,w,x,ξ,e,X) ∈ ball (σ,w,x,0,0,0) δ := by
  simp only [mem_ball,Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,max_lt_iff]
  exact ⟨hδ,hδ,hδ,hξ,he,hX⟩

theorem data_diff (σ w x e : ℝ) (ξ : Vec q) (X Y : Coeff g k) :
    ‖((σ,w,x,ξ,e,X) : Data g q k) - (σ,w,x,ξ,0,Y)‖ = max |e| ‖X-Y‖ := by
  simp [Prod.norm_def,Real.norm_eq_abs,le_max_of_le_left,abs_nonneg]

theorem Short.place (hs : G.Short k a b) (ha : 0 < S.α)
    (hx : S.x G.c t ∈ Icc a b) : S.α*|t| ∈ Icc 0 (b-a) := by
  rw [← abs_of_pos ha,← abs_mul]
  exact ⟨by positivity,abs_le.mpr (by
    unfold Scale.x at hx
    constructor <;> linarith only [hx.1,hx.2,hs.center.1,hs.center.2])⟩


structure InBox (G : Graded n g q) (k : ℕ) (a b ζ L δ : ℝ) (S : Scale q) : Prop where
  ok : G.ScaleOK k ζ L S
  param : ‖S.ξ‖ < δ
  small : S.e < δ
  regular : ∀ e ∈ ({0,S.e} : Set ℝ), ∀ x ∈ Icc a b, G.RegularSegment (gradeOrder k) (S.ξ,e) x

theorem Short.inBox (hs : G.Short k a b) (ζ L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ S in G.scales k ζ L, G.InBox k a b ζ L δ S := by
  filter_upwards [G.scale_ok k ζ L,(G.scale_xi k ζ L).eventually (ball_mem_nhds _ hδ),
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds hδ),hs.both_segments ζ L (gradeOrder k)]
    with S hS hp he hh
  exact ⟨hS,by simpa using hp,he,hh⟩

theorem InBox.slice (hb : G.InBox k a b ζ L δ S) (he : e ∈ ({0,S.e} : Set ℝ)) : |e| < δ := by
  rcases (show e = 0 ∨ e = S.e by simpa using he) with rfl|rfl
  · rw [abs_zero]; exact hb.ok.eps.trans hb.small
  rw [abs_of_pos hb.ok.eps]; exact hb.small

theorem InBox.near (hb : G.InBox k a b ζ L δ S) (hs : G.Short k a b)
    (hr : ScaleRange k ζ L) (hu : Reach k L δ R) (ht : R ≤ |t|)
    (he : e ∈ ({0,S.e} : Set ℝ)) (σ w x : ℝ) :
    (σ,w,x,S.ξ,e,G.attenuate |t|⁻¹ (G.coeffs k S e)) ∈ ball (σ,w,x,0,0,0) δ := by
  have hd := hb.ok.eps.trans hb.small
  exact far_ball hd hb.param (hb.slice he) (hu.attenuated hd ht _ (hs.coeff_bound hr hb.ok he))

theorem Far.actual (hf : G.Far k a b δ γ M) (hs : G.Short k a b)
    (hr : ScaleRange k ζ L) (hu : Reach k L δ R) (hb : G.InBox k a b ζ L δ S)
    (ht : R ≤ |t|) (hx : S.x G.c t ∈ Icc a b) (he : e ∈ ({0,S.e} : Set ℝ)) :
    Good (G.orient (sgn t)) (G.H k S e t) γ := by
  rw [hs.H_model hb.ok.pos (hu.ne ht) hx (hb.regular _ he _ hx)]
  have hd := farSet_mem g q k (side_mem (hu.ne ht)) (hs.place hb.ok.pos hx) hx
  exact (hf _ hd _ (hb.near hs hr hu ht he _ _ _)).1

end Graded
end ReturnLaws
