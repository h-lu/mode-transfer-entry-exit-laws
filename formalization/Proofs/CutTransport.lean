module

public import Statement
public import Proofs.CutList

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The scalar transport restricted to the regular set -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}

def scalar (P : Passage n d m) (δ b a : ℝ) := Real.exp (∫ t in a..b, P.transport δ t)

def unmixed (P : Passage n d m) (δ : ℝ) := P.regularSet.indicator (P.transport δ)

def along (P : Passage n d m) (δ b a : ℝ) := Real.exp (∫ t in a..b, P.unmixed δ t)

theorem scalar_pos (P : Passage n d m) (δ b a : ℝ) : 0 < P.scalar δ b a := Real.exp_pos _

theorem along_pos (P : Passage n d m) (δ b a : ℝ) : 0 < P.along δ b a := Real.exp_pos _

theorem along_self (P : Passage n d m) (δ a : ℝ) : P.along δ a a = 1 := by simp [along]

theorem along_regular (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    P.along δ b a = P.scalar δ b a := by
  unfold along scalar
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hab
    fun _ ht => indicator_of_mem (hs (Ioo_subset_Icc_self ht)) _

theorem EntrySide.along_cut (h : P.EntrySide γ) (j : Fin m) :
    P.along δ (P.right j) (P.left j) = 1 := by
  have he : (∫ t in P.left j..P.right j, P.unmixed δ t) = ∫ _ in P.left j..P.right j, (0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le (h.cuts j).2.1.le
      fun _ ht => indicator_of_notMem (fun hm : _ ∈ P.regularSet => hm.2 j ht) _
  rw [along,he,intervalIntegral.integral_zero,Real.exp_zero]

theorem EntrySide.transport_cont (h : P.EntrySide γ) (hc : ContinuousOn (P.A₁ δ) (Icc P.a P.v)) :
    ContinuousOn (P.transport δ) P.regularSet := by
  obtain ⟨U,hu,hv,hr⟩ := h.vec
  obtain ⟨_,_,hw,hl⟩ := h.row
  have hh := hl.continuousOn.mono hw
  exact (hh.clm_apply ((hc.mono (fun _ (ht : _ ∈ P.regularSet) => ht.1)).clm_apply
    (hr.continuousOn.mono hv))).sub
      (hh.clm_apply ((hr.continuousOn_deriv_of_isOpen hu (by simp)).mono hv))

theorem EntrySide.unmixed_integrable (h : P.EntrySide γ)
    (hc : ContinuousOn (P.A₁ δ) (Icc P.a P.v)) : Integrable (P.unmixed δ) :=
  (integrable_indicator_iff P.regular_compact.measurableSet).mpr
    ((h.transport_cont hc).integrableOn_compact P.regular_compact)

theorem along_chain (hi : Integrable (P.unmixed δ)) (a b x : ℝ) :
    P.along δ b a * P.along δ x b = P.along δ x a := by
  rw [along,along,along,← Real.exp_add,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]

theorem EntrySide.along_step (h : P.EntrySide γ) (hi : Integrable (P.unmixed δ))
    (ha : a ≤ P.left j) (hs : Icc a (P.left j) ⊆ P.regularSet) :
    P.along δ x a = P.scalar δ (P.left j) a * P.along δ x (P.right j) := by
  rw [← along_chain hi a (P.right j) x,
    ← along_chain hi a (P.left j) (P.right j),h.along_cut,mul_one,along_regular ha hs]

theorem EntrySide.along_u (h : P.EntrySide γ) :
    P.along δ P.u P.a = Real.exp (∫ t in P.regularSet ∩ Icc P.a P.u, P.transport δ t) := by
  rw [along,intervalIntegral.integral_of_le h.au.le,← integral_Icc_eq_integral_Ioc,
    unmixed,setIntegral_indicator P.regular_compact.measurableSet,inter_comm]

theorem EntrySide.product_eq (h : P.EntrySide γ) (hi : Integrable (P.unmixed δ))
    (hx : x ∈ Icc P.u P.v) :
    P.product δ E T x = E * P.along δ x P.a * ∏ j, T j := by
  rw [product,← along_chain hi P.a P.u x,h.along_u,
    along_regular hx.1 (Icc_subset_Icc_right hx.2 |>.trans h.finish)]
  unfold scalar carry
  ring

theorem EntrySide.regular_line (h : P.EntrySide γ) (ha : a ∈ P.regularSet) (b δ : ℝ) :
    P.regularMap δ b a (P.r a) = P.scalar δ b a • P.r b := by
  change P.scalar δ b a • P.l a (P.r a) • P.r b = _
  rw [(h.spectral ha).2.1.2.2,one_smul]

end Passage
end ReturnLaws
