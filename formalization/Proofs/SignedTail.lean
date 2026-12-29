module

public import Statement
public import Proofs.SignedCentered

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The full power of decay at the two extreme slopes -/

set_option synthInstance.maxHeartbeats 180000

namespace Branch

theorem Peak.power_tail {k : ℕ} {i : Fin k} {d : Fin k → ℝ} (hd : Peak d i) (g : ℂ) :
    ∃ R ≥ 1, ∃ C > 0, ∀ t ≥ R, ‖shift d g t‖ * t^(k-1) ≤ C := by
  let r := ‖g‖ + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (norm_nonneg _)
  have hg : ‖g‖ < r := lt_add_one _
  obtain ⟨R,hR,hs⟩ := hd.separation r
  have hp := zero_lt_one.trans_le hR
  refine ⟨R,hR,r*R^(k-1),mul_pos (zero_lt_one.trans_le hr) (by positivity),fun t ht => ?_⟩
  have hu := (one_le_div hp).mpr ht
  let z := shift d g t
  have h₀ : -(2*r) ≤ z.re := (abs_le.mp
    ((Complex.abs_re_le_norm z).trans (hd.close (hp.le.trans ht) hg hr))).1
  have h₁ : (t/R)^(k-1) ≤ ∏ j ∈ Finset.univ.erase i, ‖z-line d t j‖ := by
    have he : (Finset.univ.erase i).card = k-1 := by simp
    rw [← he,← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans hu) ?_
    intro j hj
    have hf := mul_le_mul_of_nonneg_left (hs j (Finset.mem_erase.mp hj).1) (zero_le_one.trans hu)
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hf
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.ofReal_re,line]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (zero_le_one.trans hr)]
  have hz : product (line d t) z = g := (top (Fin.pos i) _ _).root
  have hb := congrArg norm hz
  rw [norm_product,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    show line d t i = 0 by simp [line,hd.zero],Complex.ofReal_zero,sub_zero] at hb
  have ht' := (mul_le_mul_of_nonneg_left h₁ (norm_nonneg z)).trans (hb.le.trans hg.le)
  rw [div_pow,← mul_div_assoc] at ht'
  exact (div_le_iff₀ (by positivity)).mp ht'

end Branch

namespace Graded.Chain
open Branch
variable {n k m : ℕ} {G : Graded n k 0} {a b : ℝ} (hc : G.Chain m a b)
include hc

theorem deviation_tail :
    ∃ R ≥ 1, ∃ C > 0, ∀ t : ℝ, R ≤ |t| →
      ‖G.leading m t - ↑(G.envelope t)‖ * |t|^(k-1) ≤ C := by
  obtain ⟨L,hL,A,hA,hl⟩ := hc.peak_before.power_tail (G.corner m)
  obtain ⟨R,hR,B,hB,hr⟩ := hc.peak_after.power_tail (G.corner m)
  have hn := Complex.ofReal_ne_zero.mpr hc.corner_ne
  refine ⟨max L R,le_max_of_le_left hL,max A B,lt_max_of_lt_left hA,fun t ht => ?_⟩
  rw [hc.leading_sel]
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h] at ht ⊢
    refine le_max_of_le_left (le_trans ?_ (hl _ (le_of_max_le_left ht)))
    have hv : G.envelope t = t * G.slopes G.lo :=
      max_eq_left (mul_le_mul_of_nonpos_left hc.extreme h)
    have he (j) : Branch.line (G.profile G.lo (-1)) (-t) j = Branch.line G.slopes t j - G.envelope t := by
      rw [Branch.line,Branch.line,hv,profile]; ring
    rw [translate G.dim_pos hn he]; exact le_rfl
  rw [abs_of_nonneg h] at ht ⊢
  refine le_max_of_le_right (le_trans ?_ (hr _ (le_of_max_le_right ht)))
  have hv : G.envelope t = t * G.slopes G.hi :=
    max_eq_right (mul_le_mul_of_nonneg_left hc.extreme h)
  have he (j) : Branch.line (G.profile G.hi 1) t j = Branch.line G.slopes t j - G.envelope t := by
    rw [Branch.line,Branch.line,hv,profile]; ring
  rw [translate G.dim_pos hn he]; exact le_rfl

end Graded.Chain
end ReturnLaws
