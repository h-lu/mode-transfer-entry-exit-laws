module

public import Statement
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Shooting a single terminal scalar by connectedness of the initial interval -/

namespace Passage.Shooting
variable {p : ℝ → ℝ → ℝ} {a b s t σ r : ℝ}

def exits (p : ℝ → ℝ → ℝ) (a b σ : ℝ) := {r | ∃ t ∈ Icc a b,
  (∀ u ∈ Icc a t, |p r u| < 1) ∧ (1/4 < σ*p r t ∨ (t = b ∧ 0 < σ*p r t))}

theorem exits_open (hc : ContinuousOn (Function.uncurry p) (univ ×ˢ Icc a b)) :
    IsOpen (exits p a b σ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro r ⟨t,ht,hk,hp⟩
  have h₁ : ∀ᶠ z in 𝓝 r, ∀ u ∈ Icc a t, u ∈ Icc a b → |p z u| < 1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hz := hc (x := (r,u)) ⟨mem_univ _,Icc_subset_Icc_right ht.2 hu⟩
    filter_upwards [eventually_nhdsWithin_iff.mp
      (hz.abs.eventually (gt_mem_nhds (hk u hu)))] with z h h'
    exact h ⟨mem_univ _,h'⟩
  have h₂ : Continuous (fun z => σ*p z t) := by
    apply continuous_const.mul
    exact hc.comp_continuous (continuous_id.prodMk continuous_const)
      (fun z => ⟨mem_univ _, ht⟩)
  have h₃ : ∀ᶠ z in 𝓝 r, 1/4 < σ*p z t ∨ (t = b ∧ 0 < σ*p z t) := by
    rcases hp with h|⟨he,h⟩
    · filter_upwards [h₂.continuousAt.eventually (lt_mem_nhds h)] with z hz using .inl hz
    filter_upwards [h₂.continuousAt.eventually (lt_mem_nhds h)] with z hz using .inr ⟨he,hz⟩
  filter_upwards [h₁,h₃] with z hk' hp'
  exact ⟨t,ht,fun u hu => hk' u hu (Icc_subset_Icc_right ht.2 hu),hp'⟩

def Guard (p : ℝ → ℝ → ℝ) (a b : ℝ) := ∀ r t, t ∈ Icc a b →
  (∀ u ∈ Icc a t, |p r u| < 1) → ∀ s ∈ Icc a t, ∀ σ : ℝ, |σ| = 1 →
    σ*p r t ≤ 0 → σ*p r s ≤ 1/8

theorem disjoint (hg : Guard p a b) (hp : r ∈ exits p a b 1)
    (hm : r ∈ exits p a b (-1)) : False := by
  obtain ⟨s,hs,h₁,hs'⟩ := hp
  obtain ⟨t,ht,h₂,ht'⟩ := hm
  simp only [one_mul] at hs'
  simp only [neg_one_mul] at ht'
  rcases le_total s t with h|h
  · have hn : p r t < 0 := by rcases ht' with h'|⟨_,h'⟩ <;> linarith
    rcases hs' with h'|⟨he,h'⟩
    · have := hg r t ht h₂ s ⟨hs.1,h⟩ 1 abs_one (by simpa only [one_mul] using hn.le)
      linarith
    have he' : t = s := le_antisymm (he.symm ▸ ht.2) h
    exact (he' ▸ hn : p r s < 0).not_ge h'.le
  have hn : 0 < p r s := by rcases hs' with h'|⟨_,h'⟩ <;> linarith
  rcases ht' with h'|⟨he,h'⟩
  · have := hg r s hs h₁ t ⟨ht.1,h⟩ (-1) (by simp) (by simpa only [neg_one_mul,neg_nonpos] using hn.le)
    linarith
  have he' : s = t := le_antisymm (he.symm ▸ hs.2) h
  rw [he'] at hn
  linarith

theorem zero (hab : a ≤ b) (hc : ContinuousOn (Function.uncurry p) (univ ×ˢ Icc a b))
    (hi : ∀ r, p r a = r) (hg : Guard p a b) :
    ∃ r, p r b = 0 ∧ ∀ t ∈ Icc a b, |p r t| < 1 := by
  by_contra! hn
  have hcov : Icc (-(1/2)) (1/2) ⊆ exits p a b 1 ∪ exits p a b (-1) := by
    intro r hr
    by_cases h : ∀ t ∈ Icc a b, |p r t| < 1
    · have hne : p r b ≠ 0 := by
        intro he
        obtain ⟨t,ht,hu⟩ := hn r he
        exact (h _ ht).not_ge hu
      rcases lt_or_gt_of_ne hne with he|he
      · exact .inr ⟨b,right_mem_Icc.mpr hab,h,.inr ⟨rfl,by simpa⟩⟩
      exact .inl ⟨b,right_mem_Icc.mpr hab,h,.inr ⟨rfl,by simpa⟩⟩
    push Not at h
    obtain ⟨x,hx,hh⟩ := h
    have hc' : ContinuousOn (p r) (Icc a x) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hu => ⟨mem_univ _,Icc_subset_Icc_right hx.2 hu⟩)
    obtain ⟨t,ht,he,hl⟩ := first_equality hx.1 hc'.abs
      (show |p r a| < 3/4 by rw [hi,abs_lt]; constructor <;> linarith [hr.1,hr.2])
      (by linarith)
    have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2.trans hx.2⟩
    have hk : ∀ u ∈ Icc a t, |p r u| < 1 := by
      intro u hu
      rcases hu.2.eq_or_lt with e|l
      · rw [e,he]; norm_num
      linarith only [hl u ⟨hu.1,l⟩]
    rcases le_total (p r t) 0 with hl'|hl'
    · rw [abs_of_nonpos hl'] at he
      exact .inr ⟨t,ht',hk,.inl (by linarith)⟩
    rw [abs_of_nonneg hl'] at he
    exact .inl ⟨t,ht',hk,.inl (by linarith)⟩
  have he : ∀ r σ, r ∈ Icc (-(1/2)) (1/2) → 1/4 < σ*r →
      (Icc (-(1/2)) (1/2) ∩ exits p a b σ).Nonempty := by
    intro r σ hr hs
    refine ⟨r,hr,a,left_mem_Icc.mpr hab,?_,.inl (by rwa [hi])⟩
    intro u hu
    rw [le_antisymm hu.2 hu.1,hi,abs_lt]
    constructor <;> linarith [hr.1,hr.2]
  obtain ⟨r,_,hp,hm⟩ := isPreconnected_Icc _ _ (exits_open hc) (exits_open hc) hcov
    (he (1/2) 1 (by norm_num [mem_Icc]) (by norm_num))
    (he (-(1/2)) (-1) (by norm_num [mem_Icc]) (by norm_num))
  exact disjoint hg hp hm

end Passage.Shooting
end ReturnLaws
