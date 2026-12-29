module

public import Statement
public import Proofs.JetProduct
public import Proofs.StableComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A bounded forced fast variable is O(ε) in the open interval -/

open Asymptotics
set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ} {q : ℝ → Vec n}
variable {a b s t x y r d e C K A Q L M : ℝ}

theorem fading (hK : 0 < K) (hr : 0 < r) (C : ℝ) :
    Small fun e => ∀ d s t, r ≤ d*(t-s) → C*fade K e d s t ≤ e := by
  have hg := decay_pos hK
  filter_upwards [ScaleLimit.pos,ScaleLimit.linear
    (show 0 < 2*decay K*r by positivity) |C|] with e he hb
  intro d s t hs
  refine le_trans ?_ hb
  apply mul_le_mul (le_abs_self _) _ (fade_pos _ _ _ _ _).le (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity))) he.le

theorem from_edge (hd : |d| = 1) (ht : t ∈ Ioo (x-r) (x+r)) :
    ∃ s ∈ Icc (x-2*r) (x+2*r), r ≤ d*(t-s) := by
  obtain ⟨ht,ht'⟩ := ht
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with rfl|rfl
  · refine ⟨x-2*r,left_mem_Icc.mpr (by linarith),by linarith⟩
  · refine ⟨x+2*r,right_mem_Icc.mpr (by linarith),by linarith⟩

theorem interior {u w : ℝ → ℝ → Vec n} (h : Control B a b K) (hx : x ∈ Ioo a b)
    (hd : |d| = 1)
    (hu : (fun z => u z.1 z.2) =O[tube x] (fun _ => (1:ℝ)))
    (hw : (fun z => w z.1 z.2) =O[tube x] (fun _ => (1:ℝ)))
    (hf : ∀ᶠ z in tube x, HasDerivAt (u z.1)
      ((d/z.1) • B z.2 (u z.1 z.2) + w z.1 z.2) z.2) :
    (fun z => u z.1 z.2) =O[tube x] (fun z => z.1) := by
  obtain ⟨M,hM,hm⟩ := hu.exists_pos
  obtain ⟨L,hL,hl⟩ := hw.exists_pos
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (hf.and (hm.bound.and hl.bound))
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (Ioo_mem_nhds hx.1 hx.2))
  rw [Real.ball_eq_Ioo] at hs
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  have hs' : Icc (x-2*r) (x+2*r) ⊆ V ∩ Ioo a b := by
    apply Subset.trans _ hs
    intro t ht
    obtain ⟨ht,ht'⟩ := ht
    unfold r at *
    exact ⟨by linarith,by linarith⟩
  have hK := h.pos
  refine IsBigO.of_bound (1+gain K*L) ?_
  filter_upwards [((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ U from hU).and
    (h.ready.and (fading hK hr (K*M)))).prod_inl (𝓝 x),
    (eventually_mem_set.mpr (Ioo_mem_nhds (show x-r < x by linarith)
      (show x < x+r by linarith))).prod_inr (𝓝[>] (0:ℝ))] with z h1 ht
  obtain ⟨he,hc,hf'⟩ := h1
  have hz (s) (hs : s ∈ Icc (x-2*r) (x+2*r)) := hUV (a := (z.1,s)) ⟨he,(hs' hs).1⟩
  have hforce : Forced B (x-2*r) (x+2*r) z.1 K d (u z.1) (fun _ => L) := by
    intro t ht'
    obtain ⟨hd',_,hb⟩ := hz t ht'
    refine ⟨_,hd'.hasDerivWithinAt,?_⟩
    simp only [norm_one,mul_one] at hb
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨s,hs'',hst⟩ := from_edge hd ht
  have hm' := (hz s hs'').2.1
  simp only [norm_one,mul_one] at hm'
  have hc' := hc.sub (show Icc (x-2*r) (x+2*r) ⊆ Icc a b from
    fun _ ht' => Ioo_subset_Icc_self (hs' ht').2)
  apply le_trans (hc'.estimate hd hforce (Envelope.const hK hL.le) hs''
    ⟨by linarith only [ht.1,hr],by linarith only [ht.2,hr]⟩ (hr.le.trans hst))
  rw [Real.norm_eq_abs,abs_of_pos hc.2.1]
  linarith only [hf' d s z.2 hst,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm' hK.le) (fade_pos K z.1 d s z.2).le]

end Lyapunov
end ReturnLaws
