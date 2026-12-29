module

public import Statement
public import Proofs.PassageSubexp
public import Proofs.LineDerivative
public import Proofs.Short

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Regular sections and the two one-sided derivatives at cut boundaries -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

namespace EntrySide
variable (h : P.EntrySide γ)
include h

theorem au : P.a < P.u := h.2.1
theorem uv : P.u ≤ P.v := h.2.2.1
theorem unit : ‖P.θ‖ = 1 := h.2.2.2.1
theorem cuts (j) : P.a < P.left j ∧ P.left j < P.right j ∧ P.right j < P.u :=
  h.2.2.2.2.2.2.1 j
theorem ordered {j k} (hj : j < k) : P.right j < P.left k := h.2.2.2.2.2.2.2.1 j k hj

theorem vec : SmoothNear P.r P.regularSet := h.2.2.2.2.2.2.2.2.1
theorem row : SmoothNear P.l P.regularSet := h.2.2.2.2.2.2.2.2.2.1
theorem spectral (hx : x ∈ P.regularSet) :
    Leader (P.A₀ x) (P.lam x) γ ∧ UnitLine (P.A₀ x) (P.lam x) (P.r x) (P.l x) :=
  h.2.2.2.2.2.2.2.2.2.2.1 _ hx
theorem negative : P.lam P.a < 0 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem action_neg (hx : x ∈ Ioc P.a P.u) : P.S x < 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hx
theorem inward : ⟪P.θ,P.A₀ P.a P.θ⟫ < 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- The strict transient test holds at every positive real time. -/
theorem transient {t : ℝ} (ht : 0 < t) : ‖NormedSpace.exp (t • P.A₀ P.a) P.θ‖ < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht

theorem sampled_norm {t : ℕ} (ht : 0 < t) : ‖NormedSpace.exp (t • P.A₀ P.a) P.θ‖ < 1 := by
  have hcast : (t : ℝ) • P.A₀ P.a = t • P.A₀ P.a := Nat.cast_smul_eq_nsmul ℝ t (P.A₀ P.a)
  rw [← hcast]
  exact h.transient (Nat.cast_pos.mpr ht : (0 : ℝ) < t)

theorem start : P.a ∈ P.regularSet :=
  ⟨left_mem_Icc.mpr h.order.le,fun j h' => (h.cuts j).1.not_ge h'.1.le⟩

theorem finish : Icc P.u P.v ⊆ P.regularSet := fun _ hx =>
  ⟨⟨h.au.le.trans hx.1,hx.2⟩,fun j hj => (h.cuts j).2.2.not_ge (hx.1.trans hj.2.le)⟩

theorem left (j) : P.left j ∈ P.regularSet := by
  have ha := h.cuts j
  refine ⟨⟨ha.1.le,ha.2.1.le.trans (ha.2.2.le.trans h.uv)⟩,?_⟩
  intro k hk
  rcases lt_trichotomy k j with ht|rfl|ht
  · exact (h.ordered ht).not_ge hk.2.le
  · exact lt_irrefl _ hk.1
  · exact (ha.2.1.trans (h.ordered ht)).not_ge hk.1.le

theorem right (j) : P.right j ∈ P.regularSet := by
  have ha := h.cuts j
  refine ⟨⟨ha.1.le.trans ha.2.1.le,ha.2.2.le.trans h.uv⟩,?_⟩
  intro k hk
  rcases lt_trichotomy k j with ht|rfl|ht
  · exact ((h.ordered ht).trans ha.2.1).not_ge hk.2.le
  · exact lt_irrefl _ hk.2
  · exact (h.ordered ht).not_ge hk.1.le


theorem unique : UniqueDiffOn ℝ P.regularSet := by
  intro x hx
  by_cases hs : x < P.v ∧ ∀ j, x ≠ P.left j
  · apply (uniqueDiffWithinAt_Ici x).mono_nhds
    apply nhdsWithin_le_iff.mpr
    have ht : ∀ᶠ t in 𝓝[≥] x, ∀ j, t ∉ Ioo (P.left j) (P.right j) := by
      apply eventually_all.mpr
      intro j
      rcases lt_or_gt_of_ne (hs.2 j) with hu|hu
      · filter_upwards [Icc_mem_nhdsGE hu] with t hy
        exact fun h' => hy.2.not_gt h'.1
      have hv : P.right j ≤ x := le_of_not_gt fun h' => hx.2 j ⟨hu,h'⟩
      filter_upwards [self_mem_nhdsWithin] with t (hy : x ≤ t)
      exact fun h' => (hv.trans hy).not_gt h'.2
    filter_upwards [Icc_mem_nhdsGE hs.1,ht] with t hy hz
    exact ⟨⟨hx.1.1.trans hy.1,hy.2⟩,hz⟩
  have hv : P.a < x ∧ ∀ j, x ≠ P.right j := by
    push Not at hs
    by_cases h' : x < P.v
    · obtain ⟨i,rfl⟩ := hs h'
      refine ⟨(h.cuts i).1,fun j => ?_⟩
      rcases lt_trichotomy i j with hi|rfl|hi
      · exact ((h.cuts i).2.1.trans ((h.ordered hi).trans (h.cuts j).2.1)).ne
      · exact (h.cuts _).2.1.ne
      · exact (h.ordered hi).ne'
    have h'' := le_of_not_gt h'
    exact ⟨h.order.trans_le h'',fun j => ((h.cuts j).2.2.trans_le (h.uv.trans h'')).ne'⟩
  apply (uniqueDiffWithinAt_Iic x).mono_nhds
  apply nhdsWithin_le_iff.mpr
  have ht : ∀ᶠ t in 𝓝[≤] x, ∀ j, t ∉ Ioo (P.left j) (P.right j) := by
    apply eventually_all.mpr
    intro j
    rcases lt_or_gt_of_ne (hv.2 j) with hu|hu
    · have hl : x ≤ P.left j := le_of_not_gt fun h' => hx.2 j ⟨h',hu⟩
      filter_upwards [self_mem_nhdsWithin] with t (hy : t ≤ x)
      exact fun h' => (hy.trans hl).not_gt h'.1
    filter_upwards [Icc_mem_nhdsLE hu] with t hy
    exact fun h' => hy.1.not_gt h'.2
  filter_upwards [Icc_mem_nhdsLE hv.1,ht] with t hy hz
  exact ⟨⟨hy.1,hy.2.trans hx.1.2⟩,hz⟩

end EntrySide

def regularSites (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  {z : Vec q × ℝ | z.1 ∈ K ∧ z.2 ∈ (D z.1).regularSet}

theorem regular_subset : regularSites K D ⊆ sites K D := fun _ hz => ⟨hz.1,hz.2.1⟩

theorem Base.regular_compact (h : Base K D γ) : IsCompact (regularSites K D) := by
  rcases K.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp [regularSites]
  have he : regularSites K D = sites K D ∩ ⋂ k, Prod.snd ⁻¹'
      (Ioo ((D j).left k) ((D j).right k))ᶜ := by
    ext ⟨i,x⟩
    by_cases hi : i ∈ K
    · simp [regularSites,regularSet,sites,strip,hi,(h.fixed i hi j hj).1,(h.fixed i hi j hj).2]
    simp [regularSites,sites,strip,hi]
  rw [he]
  exact h.sites_compact.inter_right
    (isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl.preimage continuous_snd)

end Passage
end ReturnLaws
