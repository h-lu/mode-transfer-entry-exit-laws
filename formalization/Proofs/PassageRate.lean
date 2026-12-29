module

public import Statement
public import Proofs.PassageLinear

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrable current rates and their exact normalization -/

section
variable {n : ℕ} {A : ℝ → Op n} {g : ℝ → ℝ} {a b s t u e : ℝ}

theorem rate_chain (ha : Evolves A e a b) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (hs : s ∈ Icc a b) :
    normEvol A g e t u * normEvol A g e u s = normEvol A g e t s := by
  have hi {r x : ℝ} (hr : r ∈ Icc a b) (hx : x ∈ Icc a b) :
      IntervalIntegrable g volume r x :=
    hg.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hr hx)
  rw [normEvol,normEvol,normEvol,op_smul_mul,op_mul_smul,smul_smul,
    ha.chain ht hu hs,← Real.exp_add,← add_div,← neg_add,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi hs hu) (hi hu ht)]

theorem rate_change (A : ℝ → Op n) (g h : ℝ → ℝ) (e t s : ℝ) :
    normEvol A g e t s =
      Real.exp (((∫ x in s..t, h x) - ∫ x in s..t, g x)/e) • normEvol A h e t s := by
  rw [normEvol,normEvol,smul_smul,← Real.exp_add,← add_div]
  ring_nf

end

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

variable {s u η : ℝ} {X : ℝ → ℝ}

structure Rate (P : Passage n d m) (e η : ℝ) : Prop where
  ordered : P.a ≤ P.v
  cont : ContinuousOn P.lam (Icc P.a P.v)
  integrable : IntervalIntegrable (P.rate e) volume P.a P.v
  off : ∀ x ∈ Icc P.a P.v, (∀ j, x ∉ Icc (P.left j) (P.right j)) → P.rate e x = P.lam x
  error : (∫ x in P.a..P.v, |P.rate e x - P.lam x|) ≤ η

theorem Base.norms (h : Base K D γ) (hη : 0 < η) :
    Small fun e => ∀ i ∈ K, (D i).Rate e η := by
  filter_upwards [h.rates _ hη] with e he i hi
  have hh := he i hi
  exact ⟨(h.entry i hi).order.le,h.cont_lam hi,hh.1,hh.2.1,hh.2.2⟩

namespace Rate
variable (h : P.Rate e η)
include h

theorem plain : IntervalIntegrable P.lam volume P.a P.v :=
  h.cont.intervalIntegrable_of_Icc h.ordered

theorem section_integral (hs : s ∈ Icc P.a P.v) (ht : t ∈ Icc P.a P.v) :
    IntervalIntegrable (P.rate e) volume s t :=
  h.integrable.mono_set (by rw [uIcc_of_le h.ordered]; exact uIcc_subset_Icc hs ht)

theorem segment (hs : s ∈ Icc P.a P.v) (ht : t ∈ Icc s P.v) :
    |(∫ x in s..t, P.rate e x) - (∫ x in s..t, P.lam x)| ≤ η := by
  have hy : t ∈ Icc P.a P.v := ⟨hs.1.trans ht.1,ht.2⟩
  have hi := h.integrable.sub h.plain
  rw [← intervalIntegral.integral_sub (h.section_integral hs hy)
    (h.cont.mono (uIcc_subset_Icc hs hy)).intervalIntegrable,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply (intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
    (Eventually.of_forall fun _ => norm_nonneg _) hi.norm).trans
  simpa only [Real.norm_eq_abs] using h.error

theorem action_close (hx : x ∈ Icc P.a P.v) : |P.action e x - P.S x| ≤ η :=
  h.segment (left_mem_Icc.mpr h.ordered) hx

theorem action_diff (hs : s ∈ Icc P.a P.v) (ht : t ∈ Icc P.a P.v) :
    P.action e t - P.action e s = ∫ x in s..t, P.rate e x := by
  rw [action,action,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
    (h.section_integral (left_mem_Icc.mpr h.ordered) hs) (h.section_integral hs ht)]

theorem normalized (ha : Evolves (P.A X δ e) e P.a P.v) : P.Normalized X δ e := by
  intro l hl
  have hi : IntervalIntegrable l volume P.a P.v := by
    rcases hl with rfl|hl
    · exact h.plain
    rw [mem_singleton_iff] at hl
    rw [hl]
    exact h.integrable
  exact ⟨hi,fun s hs => ⟨by simp [normEvol,ha.self hs],
    fun _ ht _ hx => rate_chain ha h.ordered hi hx ht hs⟩⟩

end Rate
end Passage
end ReturnLaws
