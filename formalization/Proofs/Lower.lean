module

public import Statement
public import Proofs.Balance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Lower bounds for a prescribed gap at arbitrary order -/

namespace Excursion
variable {g : ℝ → ℝ} {a b s t e u : ℝ}

def pairC : ℕ → ℝ
  | 0 => 1
  | m+1 => pairC m / 4^(m+1)

theorem pairC_pos (m : ℕ) : 0 < pairC m := by
  induction m with
  | zero => exact one_pos
  | succ m ih => rw [pairC]; positivity

theorem many_pairs (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (ht : t ∈ Icc u b)
    (m p : ℕ) :
    pairC m * area u t e g ^ m * amp g e s p 0 u ≤ amp g e s (p+2*m) 0 t := by
  induction m generalizing t with
  | zero =>
    simp only [pairC,pow_zero,one_mul,mul_zero,add_zero]
    exact amp_mono cg e hs p hu ⟨hu.1.trans ht.1,ht.2⟩ ht.1
  | succ m ih =>
    have sub := Icc_subset_Icc (hs.1.trans hu.1) ht.2
    obtain ⟨x,hx,h1,h2⟩ := area_balance (cg.mono sub) (fun y hy => hg y (sub hy)) he ht.1
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply le_trans _ (amp_pair cg e hs ⟨hu.1.trans hx.1,hx.2.trans ht.2⟩
      ⟨hx.2,ht.2⟩ (p+2*m))
    have bp := area_nonneg g e ht.1
    have cp := pairC_pos m
    have ap := amp_nonneg g e hu.1 p 0
    apply le_trans _ (mul_le_mul h2
      (show pairC m * (area u t e g/4)^m * amp g e s p 0 u ≤ amp g e s (p+2*m) 0 x by
        apply le_trans _ (ih ⟨hx.1,hx.2.trans ht.2⟩)
        gcongr)
      (by positivity) (area_nonneg _ _ hx.2))
    rw [pairC,pow_succ,pow_succ,div_pow]
    exact le_of_eq (by ring)

theorem even_lower (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (m : ℕ) :
    pairC m * area s t e g ^ m ≤ amp g e s (2*m) 0 t := by
  simpa only [amp_zero,mul_one,zero_add] using
    many_pairs cg hg he hs (left_mem_Icc.mpr hs.2) ht m 0

def oddC (m : ℕ) := pairC m / 4^m * (Real.exp (-1)/2)

theorem oddC_pos (m : ℕ) : 0 < oddC m :=
  mul_pos (div_pos (pairC_pos _) (by positivity)) (by positivity)

theorem odd_lower (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hab : a ≤ b) (m : ℕ) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc s b, ∃ j : Fin 2,
      oddC m * (width a b e g * area a b e g ^ m) ≤ amp g e s (2*m+1) j t := by
  obtain ⟨u,hu,h1,h2⟩ := area_balance cg hg he hab
  obtain ⟨l,hl,r,hr,eq,hm⟩ := width_attained hab he.le cg
  let mid := (l+r)/2
  have hm1 : l ≤ mid := by unfold mid; linarith [hr.1]
  have hm2 : mid ≤ r := by unfold mid; linarith [hr.1]
  have hm' : mid ∈ Icc a b := ⟨hl.1.trans hm1,hm2.trans hr.2⟩
  have pC := pairC_pos m
  have pb := area_nonneg g e hab
  rw [eq]
  rcases le_total mid u with hmu|hum
  · refine ⟨l,hl,b,right_mem_Icc.mpr hl.2,0,?_⟩
    have sub := Icc_subset_Icc hl.1 hm'.2
    have low : (mid-l) * Real.exp (-1) ≤ amp g e l 1 0 u := by
      apply le_trans _ (amp_mono cg e hl 1 ⟨hm1,hm'.2⟩ ⟨hm1.trans hmu,hu.2⟩ hmu)
      rw [amp_start]
      exact toRight_lower (cg.mono sub) (fun x hx => hg x (sub hx)) he hm1
        ((integral_subinterval cg hg hl.1 le_rfl hm1 hm2 hr.2).trans hm)
    rw [add_comm (2*m)]
    apply le_trans _ (many_pairs cg hg he hl ⟨hm1.trans hmu,hu.2⟩ (right_mem_Icc.mpr hu.2) m 1)
    have hmid := sub_nonneg.mpr hm1
    apply le_trans _ (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) pC.le)
      low (by positivity) (mul_nonneg pC.le (pow_nonneg (area_nonneg g e hu.2) _)))
    rw [oddC,div_pow]
    unfold mid
    exact le_of_eq (by ring)
  · refine ⟨a,left_mem_Icc.mpr hab,r,⟨hl.1.trans hr.1,hr.2⟩,1,?_⟩
    have sub := Icc_subset_Icc hm'.1 hr.2
    have low := fromLeft_lower (cg.mono sub) (fun x hx => hg x (sub hx)) he hm2
      ((integral_subinterval cg hg hl.1 hm1 hm2 le_rfl hr.2).trans hm)
    have ev := (even_lower cg hg he (left_mem_Icc.mpr hab) hu m).trans
      (amp_mono cg e (left_mem_Icc.mpr hab) _ hu hm' hum)
    apply le_trans _ (amp_last cg e (left_mem_Icc.mpr hab) hm' ⟨hm2,hr.2⟩ _)
    apply le_trans _ (mul_le_mul low
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) pC.le).trans ev)
      (by positivity) (fromLeft_nonneg _ _ hm2))
    rw [oddC,div_pow]
    unfold mid
    exact le_of_eq (by ring)


theorem lower_amplitude (hab : a ≤ b) (p : ℕ) :
    ∃ c > 0, ∀ e > 0, ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → (∀ x ∈ Icc a b, 0 ≤ g x) →
      ∃ s ∈ Icc a b, ∃ t ∈ Icc s b, ∃ j : Fin 2,
        c * widthScale (width a b e g) (area a b e g) p ≤ amp g e s p j t := by
  rcases show p%2 = 0 ∨ p%2 = 1 by omega with hp|hp
  · refine ⟨pairC (p/2),pairC_pos _,fun e he g cg hg =>
      ⟨a,left_mem_Icc.mpr hab,b,right_mem_Icc.mpr hab,0,?_⟩⟩
    rw [widthScale,hp,pow_zero,one_mul]
    exact (even_lower cg hg he (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (p/2)).trans
      (le_of_eq (by rw [show 2*(p/2) = p by omega]))
  · refine ⟨oddC (p/2),oddC_pos _,fun e he g cg hg => ?_⟩
    obtain ⟨s,hs,t,ht,i,h⟩ := odd_lower cg hg he hab (p/2)
    rw [show 2*(p/2)+1 = p by omega] at h
    exact ⟨s,hs,t,ht,i,by simpa only [widthScale,hp,pow_one]⟩

theorem sharp (hab : a ≤ b) : ExcursionSharp a b := by
  intro p
  obtain ⟨c,hc,h⟩ := lower_amplitude hab p
  obtain ⟨d,hd,h'⟩ := lower_amplitude hab (p+1)
  refine ⟨min c d,lt_min hc hd,fun e he g cg hg => ?_⟩
  have hW := width_nonneg hab he.le g
  have hB := area_nonneg g e hab
  have nn (j : ℕ) : 0 ≤ widthScale (width a b e g) (area a b e g) j := by
    unfold widthScale
    positivity
  constructor
  · obtain ⟨s,hs,t,ht,j,hj⟩ := h e he g cg hg
    exact ⟨s,hs,t,ht,(mul_le_mul_of_nonneg_right (min_le_left _ _) (nn p)).trans
      (hj.trans (le_coefficient cg hg e hs ⟨hs.1.trans ht.1,ht.2⟩ p j))⟩
  · obtain ⟨s,hs,t,ht,j,hj⟩ := h' e he g cg hg
    exact ⟨s,hs,t,ht,(mul_le_mul_of_nonneg_right (min_le_right _ _) (nn (p+1))).trans
      (hj.trans (le_tail cg hg he hs ht p j))⟩

end Excursion
end ReturnLaws
