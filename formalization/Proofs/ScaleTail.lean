module

public import Statement
public import Proofs.Scale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Summing remainders in pairs -/

variable {w B C K : ℝ}

theorem paired_geometric {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {v : E} {f : ℕ → E} (h : HasSum f v)
    {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hhalf : q ≤ 1/2)
    (heven : ∀ p, ‖f (2*p)‖ ≤ a*q^p) (hodd : ∀ p, ‖f (2*p+1)‖ ≤ b*q^p) :
    ‖v‖ ≤ 2*a+2*b := by
  have ev := h.summable.comp_injective (show Function.Injective (fun p : ℕ => 2*p) by
    intro x y h; dsimp at h; omega)
  have od := h.summable.comp_injective (show Function.Injective (fun p : ℕ => 2*p+1) by
    intro x y h; dsimp at h; omega)
  rw [h.unique (ev.hasSum.even_add_odd (f := f) od.hasSum)]
  exact (norm_add_le _ _).trans (add_le_add (geometric_half ev.hasSum ha hq hhalf heven)
    (geometric_half od.hasSum hb hq hhalf hodd))

theorem scale_pair_power (w B C : ℝ) (N p : ℕ) :
    C^(2*p+N+1) * widthScale w B (2*p+N) =
      (C^(N+1) * widthScale w B N) * (C^2*B)^p := by
  rw [add_comm (2*p),scale_add_pairs,mul_pow,← pow_mul,
    show N+2*p+1 = (N+1)+2*p by omega,pow_add]
  ring

namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {D : Blocks n k} {s t e : ℝ}

theorem scale_tail (h : HasSum (fun p => D.M e p t s) (D.V e t s))
    (hC : 0 < C) (hw : 0 ≤ w) (hb : 0 ≤ B) (hw' : w ≤ K)
    (hB : B ≤ K*w) (hsmall : C^2 * B ≤ 1/2)
    (hm : ∀ p, ‖D.M e p t s‖ ≤ C^(p+1) * widthScale w B p) (N : ℕ) :
    ‖D.tail e N t s‖ ≤ (2*(1+C*K)) * C^(N+2) * widthScale w B (N+1) := by
  have hn := scale_nonneg hw hb (N+1)
  have hn' := scale_nonneg hw hb (N+2)
  have h1 := fun p => (hm (2*p+(N+1))).trans_eq (scale_pair_power w B C (N+1) p)
  have h2 (p : ℕ) : ‖D.M e (2*p+1+(N+1)) t s‖ ≤
      (C^(N+2+1) * widthScale w B (N+2)) * (C^2*B)^p := by
    rw [show 2*p+1+(N+1) = 2*p+(N+2) by omega,← scale_pair_power]
    exact hm _
  apply (paired_geometric (tail_hasSum h N) (by positivity) (by positivity)
    (by positivity) hsmall h1 h2).trans
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (scale_ratio hw hb hw' hB (N+1)) (by positivity : 0 ≤ C^(N+2+1))) (by norm_num : (0:ℝ) ≤ 2)))
  exact le_of_eq (by ring)

end Blocks


theorem scale_constants (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ G > 0, ∃ w₀ > 0, K ≤ G ∧ C ≤ G ∧
      ∀ w B, 0 ≤ w → 0 ≤ B → B ≤ K*w → w < w₀ →
        w ≤ K ∧ C^2 * B ≤ 1/2 ∧ ∀ N : ℕ, 2*(1+C*K)*C^(N+2) ≤ G^(N+2) := by
  let F := 2*(1+C*K)
  have kp := one_pos.trans_le hK
  have hf : 1 ≤ F := by unfold F; nlinarith [mul_pos hC kp]
  refine ⟨max K (F*C), kp.trans_le (le_max_left _ _), min 1 ((1/2)/(C^2*K)),
    by positivity, le_max_left _ _,(le_mul_of_one_le_left hC.le hf).trans (le_max_right _ _),?_⟩
  intro w B _ _ hb hw
  obtain ⟨hw1,hw2⟩ := lt_min_iff.mp hw
  refine ⟨hw1.le.trans hK,?_,fun N => ?_⟩
  · apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
    rw [← mul_assoc,mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < C^2*K)).mp hw2).le
  · apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hf) hC.le)
      (le_max_right K (F*C)) (N+2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hf (by omega)) (by positivity)

namespace Leaders
variable {n k h H : ℕ} {T : Leaders k h} {D : Blocks n k} {a b e M L s t : ℝ}

theorem valid_bounds (hk : 2 ≤ k) (hab : a < b) (hL : 0 < L) (n H : ℕ) (M : ℝ) :
    ∃ C > 0, ∃ w₀ > 0, ∀ e > 0, ∀ D : Blocks n k, D.Bounded a b M L →
      ∀ h ≤ H, ∀ T : Leaders k h, T.Valid D a b →
        let w := T.w D e
        let B := T.Bstar D e
        w^2/(2*Real.exp 1) ≤ B ∧ B ≤ C*w ∧ D.Series a b e ∧
          D.Bounds a b e C 1 (widthScale w B) (w < w₀) := by
  let K := max 1 ((b-a)*Real.exp 1)
  have cp := massK_pos (k := k) (by omega) H a b L
  obtain ⟨C,hC,w₀,hw₀,hkC,hcC,hsc⟩ := scale_constants cp (show 1 ≤ K from le_max_left _ _)
  refine ⟨C,hC,w₀,hw₀,fun e he D hd h hh T ht => ?_⟩
  have wp := ht.w_pos hk hd hab.le he
  have bn := ht.B_nonneg hk hd hab.le he
  have aw : T.Bstar D e ≤ K*T.w D e := (ht.area_w hk hd hab.le he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) wp.le)
  refine ⟨ht.w_area hk hd hab.le he,aw.trans (mul_le_mul_of_nonneg_right hkC wp.le),
    hd.series hL he,?_⟩
  intro s hs t hst p
  have ht' : t ∈ Icc a b := ⟨hs.1.trans hst.1,hst.2⟩
  have hm := ht.bound_mass hk hd hL he hh hs hst
  refine ⟨(hm p).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cp.le hcC _)
    (scale_nonneg wp.le bn p)),fun hsmall => ?_⟩
  obtain ⟨hw,hb,hn⟩ := hsc _ _ wp.le bn aw hsmall
  apply (Blocks.scale_tail (hd.hasSum_M he.ne' hs ht') cp wp.le bn hw aw hb
    (fun q => (hd.norm_M e hs ht' hst.1 q).trans (hm q)) p).trans
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (hn p) (scale_nonneg wp.le bn _)

end Leaders
end ReturnLaws
