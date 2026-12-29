module

public import Statement
public import Proofs.CutOrdered
public import Proofs.CutData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Cancellation between the action and all current-rate factors -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}



def normalization (P : Passage n d m) (e b a : ℝ) :=
  Real.exp (((∫ t in a..b, P.lam t) - ∫ t in a..b, P.rate e t)/e)

def unstarred (P : Passage n d m) (X : ℝ → ℝ) (δ e : ℝ) (j : Fin m) :=
  P.l (P.right j) (Arc.plain P X δ e (P.right j) (P.left j) (P.r (P.left j)))

theorem factor_eq (P : Passage n d m) (X : ℝ → ℝ) (δ e : ℝ) (j : Fin m) :
    P.factor X δ e j = P.normalization e (P.right j) (P.left j) * P.unstarred X δ e j := by
  rw [factor,V,rate_change _ _ P.lam,smul_apply,map_smul,smul_eq_mul]
  rfl

namespace Rate
variable (h : P.Rate e η)
include h

theorem lam_section (ha : a ∈ Icc P.a P.v) (hb : b ∈ Icc P.a P.v) :
    IntervalIntegrable P.lam volume a b :=
  (h.cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

theorem normalization_chain (ha : a ∈ Icc P.a P.v) (hb : b ∈ Icc P.a P.v)
    (hx : x ∈ Icc P.a P.v) :
    P.normalization e b a * P.normalization e x b = P.normalization e x a := by
  rw [normalization,normalization,normalization,← Real.exp_add,← add_div,
    ← intervalIntegral.integral_add_adjacent_intervals (h.lam_section ha hb) (h.lam_section hb hx),
    ← intervalIntegral.integral_add_adjacent_intervals (h.section_integral ha hb)
      (h.section_integral hb hx)]
  ring_nf

theorem regular_one (hp : P.EntrySide γ) (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    P.normalization e b a = 1 := by
  rw [normalization,h.regular hp hab hs,sub_self,zero_div,Real.exp_zero]

theorem convert_list (hp : P.EntrySide γ) (hx : x ∈ Icc P.u P.v) (hl : P.Itinerary x s l) :
    (l.map (P.factor X δ e)).prod =
      P.normalization e x s * (l.map (P.unstarred X δ e)).prod := by
  induction hl with
  | last hlt hs =>
    rw [h.regular_one hp hlt.le hs,one_mul,List.map_nil,List.map_nil]
  | @step s j l hlt hs _ ih =>
    have h₀ := (hs (left_mem_Icc.mpr hlt.le)).1
    have h₁ := (hp.left j).1
    have h₂ := (hp.right j).1
    have h₃ := (hp.finish hx).1
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih,factor_eq,
      ← h.normalization_chain h₀ h₁ h₃,h.regular_one hp hlt.le hs,
      ← h.normalization_chain h₁ h₂ h₃]
    ring

omit h in
theorem physical (P : Passage n d m) (e x : ℝ) :
    Real.exp (P.action e x/e) * P.normalization e x P.a = Real.exp (P.S x/e) := by
  rw [action,normalization,S,← Real.exp_add,← add_div,add_sub_cancel]

theorem product_data (hp : P.EntrySide γ) (hc : ContinuousOn (P.A₁ δ) (Icc P.a P.v)) :
    P.ProductData X δ e := by
  intro x hx E
  refine ⟨hp.matrix_product (hp.unmixed_integrable hc) hx (P.factor X δ e) E,?_⟩
  have hv := h.convert_list (δ := δ) (X := X) hp hx (hp.complete hx)
  rw [indices_prod,indices_prod] at hv
  change Real.exp (P.action e x/e) * P.product δ E (P.factor X δ e) x =
    Real.exp (P.S x/e) * P.product δ E (P.unstarred X δ e) x
  rw [product,product,hv,← physical]
  ring

end Rate

namespace Plant.Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}

theorem products (hδ : H.Tiny δ) (hx : Stop X H.r) :
    Small fun e => ∀ i ∈ K, (D i).ProductData X δ e := by
  obtain ⟨M,hM⟩ := (expansion hδ hx).exists
  filter_upwards [R.base.norms one_pos,hM] with e he hm i hi
  exact (he i hi).product_data (R.base.entry i hi) (hm i hi).corr

end Plant.Gauge

end Passage
end ReturnLaws
