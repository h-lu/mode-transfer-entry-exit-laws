module

public import Statement
public import Proofs.CellShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The normalized primitive and the relative endpoint-distance estimate -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}
open Polynomial
variable {p q : Polynomial ℝ} {η K : ℝ}

theorem fraction_error {A B L R Δ : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hη : 0 ≤ η) (he : η ≤ 1/2) (hl : |L-A| ≤ η*A) (hr : |R-B| ≤ η*B)
    (hd : (A+B)*Δ = A*R-B*L) : |Δ| ≤ 4*η*min |L| |R| := by
  have hh : (A+B)*|Δ| ≤ 2*η*A*B := by
    rw [← abs_of_pos (add_pos ha hb),← abs_mul,hd,
      show A*R-B*L = A*(R-B)-B*(L-A) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    linarith only [mul_le_mul_of_nonneg_left hr ha.le,mul_le_mul_of_nonneg_left hl hb.le]
  have h₁ : A ≤ 2*|L| := by
    linarith only [mul_le_mul_of_nonneg_right he ha.le,(abs_le.mp hl).1,le_abs_self L]
  have h₂ : B ≤ 2*|R| := by
    linarith only [mul_le_mul_of_nonneg_right he hb.le,(abs_le.mp hr).1,le_abs_self R]
  rcases le_total |L| |R| with h|h
  · rw [min_eq_left h]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hh,mul_nonneg ha.le (abs_nonneg Δ),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ η*B by positivity)]
  · rw [min_eq_right h]
    apply le_of_mul_le_mul_left _ ha
    linarith only [hh,mul_nonneg hb.le (abs_nonneg Δ),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ η*A by positivity)]

theorem FixedSign.mass_eq (hp : FixedSign (fun s => p.eval s) l r) (hlr : l ≤ r)
    (ht : t ∈ Icc l r) :
    (∫ s in l..t, |p.eval s|) = |(primitive p).eval t - (primitive p).eval l| := by
  have hsub := uIcc_subset_Icc (left_mem_Icc.mpr hlr) ht
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_diff p x)
    (p.continuous.intervalIntegrable _ _)]
  rcases hp.cases with h|h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1
      (fun x hx => h _ (Icc_subset_Icc le_rfl ht.2 hx)))]
    exact intervalIntegral.integral_congr fun x hx => abs_of_nonneg (h _ (hsub hx))
  · have hn := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (f := fun s => -p.eval s) (fun x hx =>
        neg_nonneg.mpr (h x (Icc_subset_Icc le_rfl ht.2 hx)))
    rw [intervalIntegral.integral_neg,neg_nonneg] at hn
    rw [abs_of_nonpos hn,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x hx => abs_of_nonpos (h _ (hsub hx))


theorem hermite_degree (hn : 1 ≤ n) (α l r : ℝ) (f : ℝ → ℝ) :
    (hermite n α l r f).natDegree ≤ n := by
  unfold hermite
  apply (natDegree_add_le _ _).trans
  refine max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_)
  apply (natDegree_sub_le _ _).trans
  refine max_le ((primitive_degree _).trans ?_) (by simp)
  exact (Nat.succ_le_succ (descend_degree _ _ _ _ _ _)).trans (by omega)

theorem hermite_at (hp : p = descend n α l r f (n-1)) (x : ℝ) :
    (hermite n α l r f).eval x = f l +
      ((f r - f l) / ((primitive p).eval r - (primitive p).eval l)) *
      ((primitive p).eval x - (primitive p).eval l) := by
  simp only [hermite,eval_add,eval_C,eval_mul,eval_sub,hp]

theorem hermite_ends (hp : p = descend n α l r f (n-1))
    (hne : (primitive p).eval r - (primitive p).eval l ≠ 0) :
    (hermite n α l r f).eval l = f l ∧ (hermite n α l r f).eval r = f r := by
  rw [hermite_at hp l,hermite_at hp r,sub_self,mul_zero,add_zero,div_mul_cancel₀ _ hne,
    add_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem hermite_relation (hp : p = descend n α l r f (n-1))
    (hne : (primitive p).eval r - (primitive p).eval l ≠ 0)
    (hf : f r - f l ≠ 0) (hz : (hermite n α l r f).eval z = 0) :
    ((primitive p).eval z - (primitive p).eval l) /
      ((primitive p).eval r - (primitive p).eval l) = - f l / (f r - f l) := by
  rw [hermite_at hp] at hz
  rw [div_eq_div_iff hne hf]
  field_simp at hz
  linarith only [hz]

theorem primitive_error (h : Relative (deriv f) (fun x => p.eval x) l r η)
    (hg : FixedSign (deriv f) l r) (hc : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, HasDerivAt f (deriv f t) t)
    (hl : f l < 0) (hr : 0 < f r) (ht : t ∈ Ioo l r) (h₀ : f t = 0)
    (hη : 0 ≤ η) (he : η ≤ 1/2)
    (hne : (primitive p).eval r - (primitive p).eval l ≠ 0)
    (hz : ((primitive p).eval z - (primitive p).eval l) /
      ((primitive p).eval r - (primitive p).eval l) = - f l / (f r - f l)) :
    |(primitive p).eval z - (primitive p).eval t| ≤
      4*η*mass (fun x => (primitive p).eval x) l r t := by
  have hi {x y : ℝ} := h.increment (x := x) (y := y) hg hc (primitive p).continuous.continuousOn hd
    (fun x _ => primitive_diff p x)
  have hlr := (ht.1.trans ht.2).le
  have hv := hi (left_mem_Icc.mpr hlr) (Ioo_subset_Icc_self ht)
  have hw := hi (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hlr)
  rw [h₀,zero_sub,abs_of_pos (neg_pos.mpr hl)] at hv
  rw [h₀,sub_zero,abs_of_pos hr] at hw
  rw [div_eq_div_iff hne (sub_pos.mpr (hl.trans hr)).ne'] at hz
  rw [mass,abs_sub_comm ((primitive p).eval t) ((primitive p).eval r)]
  exact fraction_error (neg_pos.mpr hl) hr hη he hv hw (by linarith only [hz])


theorem Data.approx {M : ℝ} (h : Data n α T (M*e) f)
    (ha : Adjacent n T f l r) (ht : t ∈ Ioo l r) (h₀ : f t = 0) (hl : f l < 0)
    (hK : 1 ≤ K) (hext : Extrapolate n K)
    (he : 0 < e) (hη : M*e ≤ 1/2) (hη' : 4*(M*e)*(K+1) ≤ 1/2)
    (hC : 8*K*M ≤ C) : Approx n α l r t e C f := by
  let p := descend n α l r f (n-1)
  have hn := h.order
  have hp := h.slope ha (k := n-1) (by omega)
  have hdeg : p.natDegree ≤ n := (descend_degree _ _ _ _ _ _).trans (by omega)
  obtain ⟨hc,hd⟩ := h.source ha
  have hv := (h.first ha).varies hc hd
  have ht' := Ioo_subset_Icc_self ht
  have hll := left_mem_Icc.mpr ha.1.le
  have hrr := right_mem_Icc.mpr ha.1.le
  have hr : 0 < f r := by
    rcases hv with hm|hm
    · exact h₀.symm.trans_lt (hm ht' hrr ht.2)
    · exact False.elim ((hm hll ht' ht.1).not_ge (hl.le.trans_eq h₀.symm))
  have hg := hp.varies (primitive p).continuous.continuousOn (fun x _ => primitive_diff p x)
  have hne : (primitive p).eval r - (primitive p).eval l ≠ 0 := by
    rcases hg with hm|hm
    · exact (sub_pos.mpr (hm hll hrr ha.1)).ne'
    · exact (sub_neg.mpr (hm hll hrr ha.1)).ne
  obtain ⟨h₁,h₂⟩ := hermite_ends (n := n) (α := α) (f := f) rfl hne
  have hne' := (sub_pos.mpr (hl.trans hr)).ne'
  refine ⟨hermite_degree (by omega) _ _ _ _,h₁,h₂,(hl.trans hr).ne',
    fun s hs => abs_pos.mpr (hp.nz s hs),?_,?_⟩
  · rw [hp.mass_eq ha.1.le hrr]
    exact abs_pos.mpr hne
  obtain ⟨z,hz,he'⟩ := intermediate_value_Ioo ha.1.le
    (hermite n α l r f).continuous.continuousOn (show (0:ℝ) ∈ Ioo
      ((hermite n α l r f).eval l) ((hermite n α l r f).eval r) from
        ⟨h₁.trans_lt hl,hr.trans_eq h₂.symm⟩)
  have hrat := hermite_relation rfl hne hne' he'
  refine ⟨z,hz,he',?_,?_⟩
  · rw [hp.mass_eq ha.1.le (Ioo_subset_Icc_self hz),hp.mass_eq ha.1.le hrr,← abs_div,hrat,
      abs_of_pos (div_pos (neg_pos.mpr hl) (sub_pos.mpr (hl.trans hr)))]
  · have hb := primitive_error (h.relative ha) (h.first ha) hc hd hl hr ht h₀
      h.small.1 hη hne hrat
    apply (relative_shift hext hK hdeg (h.ordered ha) (primitive_diff p) hp ht'
      (Ioo_subset_Icc_self hz) (mul_nonneg (by norm_num) h.small.1) hη' hb).trans
    have hm : 0 ≤ margin l r t := le_min (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)
    exact mul_le_mul_of_nonneg_right
      ((show 2*K*(4*(M*e)) = 8*K*M*e by ring).trans_le
        (mul_le_mul_of_nonneg_right hC he.le)) hm

end Cell
end ReturnLaws
