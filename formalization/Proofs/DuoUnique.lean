module

public import Statement
public import Proofs.DuoBlock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniqueness of the separated factors and invariance of the spectral projection -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

theorem real_blocks (hg : g ≤ n) (hb : blockPart g B = B) :
    (mat B).charpoly =
      (mat (groupBlock g B)).charpoly * (mat (lowerBlock g B)).charpoly := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  simpa only [Polynomial.map_mul,cp,Matrix.charpoly_map] using cp_blocks hg hb

theorem same_head_of_below (hg : g ≤ n) (hb : blockPart g B = B)
    (hh : blockPart g H = H) (he : cp B = cp H)
    (h : ∀ z : ℂ, (cp (groupBlock g B)).eval z = 0 → Below (lowerBlock g H) z.re) :
    (mat (groupBlock g H)).charpoly = (mat (groupBlock g B)).charpoly := by
  have hc : IsCoprime (mat (groupBlock g B)).charpoly (mat (lowerBlock g H)).charpoly := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro z
    rw [← cp_eval,← cp_eval]
    by_cases hz : (cp (groupBlock g B)).eval z = 0
    · exact .inr fun h' => lt_irrefl _ (h z hz z h')
    exact .inl hz
  have hr : (mat B).charpoly = (mat H).charpoly := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    simpa only [cp,Matrix.charpoly_map] using he
  rw [real_blocks hg hb,real_blocks hg hh] at hr
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Matrix.charpoly_monic _)
    (Matrix.charpoly_monic _) (hc.dvd_of_dvd_mul_right (hr ▸ dvd_mul_right _ _))
  simp

theorem same_head (hg : g ≤ n) (hb : blockPart g B = B) (hs : Separated g B)
    (hh : blockPart g H = H) (ht : Separated g H) (he : cp B = cp H) :
    (mat (groupBlock g H)).charpoly = (mat (groupBlock g B)).charpoly := by
  by_cases h : ∀ z : ℂ, (cp (groupBlock g B)).eval z = 0 → Below (lowerBlock g H) z.re
  · exact same_head_of_below hg hb hh he h
  unfold Below at h
  push Not at h
  obtain ⟨z,hz,w,hw,hle⟩ := h
  symm
  apply same_head_of_below hg hh hb he.symm
  exact fun u hu v hv => (hs z hz v hv).trans_le (hle.trans (ht u hu w hw).le)

theorem insert_top (hg : g ≤ n) (hb : blockPart g B = B) (x : Vec g) :
    B (insertAt n g 0 x) = insertAt n g 0 (groupBlock g B x) := by
  rw [blocked hb, fst_insert hg, snd_upper hg, map_zero, fuse, map_zero, add_zero]

theorem insert_bottom (hg : g ≤ n) (hb : blockPart g B = B) (x : Vec (n-g)) :
    B (insertAt n (n-g) g x) = insertAt n (n-g) g (lowerBlock g B x) := by
  rw [blocked hb, fst_lower hg, snd_insert hg, map_zero, fuse, map_zero, zero_add]

theorem intertwiner (hg : g ≤ n) (hb : blockPart g B = B) (hs : Separated g B)
    (hh : blockPart g H = H) (ht : Separated g H) (he : cp B = cp H)
    (hz : B*T = T*H) : blockPart g T = T := by
  have hd := same_head hg hb hs hh ht he
  have hu := ht.coprime
  have hl := hs.coprime
  rw [hd] at hu
  rw [← hd] at hl
  apply block_of_invariant hg
  · intro x hx
    have h (v : Vec (n-g)) : groupBlock g B (fstC g n (T (insertAt n (n-g) g v))) =
        fstC g n (T (insertAt n (n-g) g (lowerBlock g H v))) := by
      rw [← fst_block hg hb,← mul_apply_eq_comp,hz,mul_apply_eq_comp,insert_bottom hg hh]
    rw [← fuse_split g x,fuse,hx,map_zero,zero_add]
    exact intertwine_zero hu ((fstC g n).comp (T.comp (insertAt n (n-g) g))) h _
  · intro x hx
    have h (v : Vec g) : lowerBlock g B (sndC g n (T (insertAt n g 0 v))) =
        sndC g n (T (insertAt n g 0 (groupBlock g H v))) := by
      rw [← snd_block hg hb,← mul_apply_eq_comp,hz,mul_apply_eq_comp,insert_top hg hh]
    rw [← fuse_split g x,fuse,hx,map_zero,add_zero]
    exact intertwine_zero hl.symm ((sndC g n).comp (T.comp (insertAt n g 0))) h _

end Duo
end ReturnLaws
