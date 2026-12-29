module

public import Statement
public import Proofs.PassageRegular

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Existence of smooth stopping functions -/

namespace Stop
variable {ρ : ℝ} {X : ℝ → ℝ}

theorem zero (h : Stop X ρ) : X 0 = 0 := by
  obtain ⟨l,hl,he⟩ := h.2.2.1
  exact he (left_mem_Icc.mpr hl.le)

def cutoff (ρ t : ℝ) := (1 - Real.smoothTransition (2*t/ρ-1))*t

theorem cutoff_cd (ρ : ℝ) : ContDiff ℝ ∞ (cutoff ρ) := by
  have h : ContDiff ℝ ∞ (fun t => Real.smoothTransition (2*t/ρ-1)) :=
    Real.smoothTransition.contDiff.comp (f := fun t => 2*t/ρ-1) (by fun_prop)
  exact (contDiff_const.sub h).mul contDiff_id

theorem cutoff_zero (hρ : 0 < ρ) {t : ℝ} (ht : ρ ≤ t) : cutoff ρ t = 0 := by
  have h : 1 ≤ 2*t/ρ-1 := by rw [le_sub_iff_add_le,le_div_iff₀ hρ]; linarith
  rw [cutoff,Real.smoothTransition.one_of_one_le h,sub_self,zero_mul]

theorem make (hρ : 0 < ρ) : Stop (cutoff ρ) ρ := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,(cutoff_cd ρ).contDiffOn⟩,?_,
    ⟨ρ/2,half_pos hρ,?_⟩,0,(eventually_ge_atTop ρ).mono fun _ ht => cutoff_zero hρ ht⟩
  · intro t ht
    rcases le_total ρ t with h|h
    · rw [cutoff_zero hρ h]
      exact left_mem_Icc.mpr hρ.le
    have ht₀ : 0 ≤ t := ht
    exact ⟨mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) ht₀,
      (mul_le_of_le_one_left ht₀ (sub_le_self _ (Real.smoothTransition.nonneg _))).trans h⟩
  intro t ht
  have h : 2*t/ρ-1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hρ).mpr (by linarith [ht.2]))
  simp [cutoff,Real.smoothTransition.zero_of_nonpos h]

end Stop


theorem compact_positive {E : Type} [TopologicalSpace E] {K : Set E} {g : E → ℝ}
    (hk : IsCompact K) (hg : ContinuousOn g K) (hp : ∀ x ∈ K, 0 < g x) :
    ∃ r > 0, ∀ x ∈ K, r < g x := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun _ hx => False.elim (by simp [h] at hx)⟩
  obtain ⟨z,hz,hl⟩ := hk.exists_isMinOn h hg
  exact ⟨g z/2,half_pos (hp _ hz),fun _ hx => (half_lt_self (hp _ hz)).trans_le (hl hx)⟩

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

theorem Base.starting (h : Base K D γ) :
    ∃ r > 0, ∀ i ∈ K, let P := D i
      P.a + r < P.u ∧ (∀ j, P.a+r < P.left j) ∧
        ∀ x ∈ Icc P.a (P.a + r), P.lam x < -r := by
  obtain ⟨u,hu,hu'⟩ := compact_positive h.compact (h.u.sub h.entry_cont)
    (fun _ hi => sub_pos.mpr (h.entry _ hi).au)
  have hc (j : Fin m) : ContinuousOn (fun i => (D i).left j) K := by
    intro i hi
    exact continuousWithinAt_const.congr (fun k hk => congrFun (h.fixed k hk i hi).1 j) rfl
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, ∀ i ∈ K, (D i).a + r < (D i).left j := by
    apply eventually_all.mpr
    intro j
    obtain ⟨v,hv,hv'⟩ := compact_positive h.compact ((hc j).sub h.entry_cont)
      (fun i hi => sub_pos.mpr ((h.entry i hi).cuts j).1)
    filter_upwards [Ioo_mem_nhdsGT hv] with r hr i hi
    exact add_lt_of_lt_sub_left (hr.2.trans (hv' i hi))
  have ha := h.entry_cont.comp (continuous_fst.continuousOn (s := sites K D))
    (fun _ hz => hz.1)
  obtain ⟨c,hc,hc'⟩ := compact_positive h.sites_compact
    ((continuousOn_snd.sub ha).add (h.lam_cont.neg.sup (continuousOn_const (c := 0)))) (by
      intro z hz
      change 0 < z.2 - (D z.1).a + max (-(D z.1).lam z.2) 0
      rcases hz.2.1.eq_or_lt with he|he
      · rw [← he,sub_self,zero_add]
        exact lt_max_of_lt_left (neg_pos.mpr (h.entry _ hz.1).negative)
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr he) (le_max_right _ _))
  obtain ⟨r,hr,hr',h₀⟩ := (hh.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hc))))).exists
  refine ⟨r,hr'.1,fun i hi => ?_⟩
  have hu₀ : (D i).a+r < (D i).u := add_lt_of_lt_sub_left (hr'.2.trans (hu' i hi))
  refine ⟨hu₀,fun j => hr j i hi,?_⟩
  intro x hx
  have he : c < x - (D i).a + max (-(D i).lam x) 0 := hc' (i,x)
    ⟨hi,hx.1,hx.2.trans (hu₀.le.trans (h.entry _ hi).uv)⟩
  rcases max_choice (-(D i).lam x) 0 with he'|he' <;> rw [he'] at he <;>
    linarith only [he,hx.2,h₀.2,h₀.1]


theorem Base.short (h : Base K D γ) {X : ℝ → ℝ} (hx : Stop X ρ) :
    ∃ l, ∀ i ∈ K, (D i).Short X l := by
  obtain ⟨l,hl,he⟩ := hx.2.2.1
  obtain ⟨r,hr,hw⟩ := h.starting
  refine ⟨min r l,?_⟩
  intro i hi
  have ha := add_le_add_right (min_le_left r l) (D i).a
  exact ⟨lt_min hr hl,ha.trans_lt (hw i hi).1,fun j => ha.trans_lt ((hw i hi).2.1 j),
    he.mono (Icc_subset_Icc le_rfl (min_le_right _ _)),fun x h' =>
      ((hw i hi).2.2 _ (Icc_subset_Icc le_rfl ha h')).trans (neg_neg_of_pos hr)⟩

end Passage
end ReturnLaws
