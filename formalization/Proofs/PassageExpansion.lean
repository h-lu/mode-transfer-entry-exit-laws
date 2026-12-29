module

public import Statement
public import Proofs.PassageCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform displaced Taylor estimates on the whole physical interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}

def sections (H : R.Gauge) : Zone (Vec q × ℝ) :=
  ⟨sites K D,H.zone.params,H.zone.opened⟩

def axis (D : Vec q → Passage n d m) (z : Vec q × ℝ) := ((z.1,(D z.1).a),z.2)

theorem axis_bound (H : R.Gauge) : Bound H.sections (fun z _ _ => axis D z) := by
  have hs : MapsTo Prod.fst (sites K D) K := fun _ h => h.1
  have hc : ContinuousOn (axis D) (sites K D) :=
    (continuousOn_fst.prodMk (R.base.entry_cont.comp continuousOn_fst hs)).prodMk continuousOn_snd
  obtain ⟨C,hC⟩ := R.base.sites_compact.exists_bound_of_continuousOn hc
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,fun _ hi _ _ _ _ =>
    (hC _ hi).trans (le_max_right _ _)⟩

theorem fst_mem (H : R.Gauge) : MapsTo Prod.fst H.sections.family H.zone.family :=
  fun _ hi => hi.1

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def bundle (δ : ℝ) : Field (Vec q × ℝ) (Vec d × Op n × ℝ) := fun z _ => F.curve δ z.1 z.2

theorem bundle_jet (hδ : H.Tiny δ) (hx : Stop X H.r) (k : ℕ) :
    Jet H.sections k 0 (F.bundle δ) := by
  have hb := Stop.reflect_jet H.radius hx
  have hp : Bound H.zone (fun _ _ => id) :=
    ⟨H.r,H.radius,fun _ _ _ _ _ he => by simpa only [id_eq,Real.norm_eq_abs] using! param he⟩
  have hw := (F.final_jet hδ hb k).pull H.fst_mem Subset.rfl
  have he := (H.parameter_jet k).pull H.fst_mem Subset.rfl
  have hj := (Jet.fixed k H.axis_bound.rate).pair (hw.pair he)
  have hB := H.axis_bound.pair (((F.final_bound hδ hb).pull H.fst_mem Subset.rfl).pair
    (hp.pull H.fst_mem Subset.rfl))
  exact hj.map hB (φ := fun z => R.gaugeValue (z.1.1,z.1.2,z.2.1,0,z.2.2))
    (R.gaugeValue_cd.comp (by fun_prop))

include F in
theorem increment (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ C > 0, ∀ e ∈ Ioc 0 (H.r/2), ∀ i ∈ K, let P := D i
      ‖P.star X δ e - P.w₀‖ ≤ C*e ∧
      ∀ x ∈ Icc P.a P.v, ‖P.A X δ e x - P.A₀ x‖ ≤ C*e ∧
        |P.k x (P.star X δ e) 0 e - P.k₀ x| ≤ C*e := by
  obtain ⟨C,hC,h⟩ := (F.bundle_jet hδ hx 1).first_order H.right_zone
  refine ⟨C,hC,fun e he i hi => ?_⟩
  have hu (x) (ht : x ∈ Icc (D i).a (D i).v) :
      let P := D i
      ‖P.star X δ e - P.w₀‖ ≤ C*e ∧ ‖P.A X δ e x - P.A₀ x‖ ≤ C*e ∧
        |P.k x (P.star X δ e) 0 e - P.k₀ x| ≤ C*e := by
    have hh := h e he (i,x) ⟨hi,ht⟩
    simp only [bundle,F.curve_eq hi hδ hx ht (H.in_right ⟨he.1.le,he.2⟩),
      F.curve_zero hi hδ ht,Prod.mk_sub_mk,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hh
    exact hh
  exact ⟨(hu _ (left_mem_Icc.mpr (R.base.entry i hi).order.le)).1,fun _ ht => (hu _ ht).2⟩

include F in
theorem taylor (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ C > 0, ∀ e ∈ Ioc 0 (H.r/2), ∀ i ∈ K, let P := D i
      ‖P.star X δ e - P.w₀ - e • P.shift δ‖ ≤ C*e^2 ∧
      ∀ x ∈ Icc P.a P.v, ‖P.A X δ e x - P.A₀ x - e • P.A₁ δ x‖ ≤ C*e^2 ∧
        |P.k x (P.star X δ e) 0 e - P.k₀ x - e*P.k₁ δ x| ≤ C*e^2 := by
  obtain ⟨C,hC,h⟩ := (F.bundle_jet hδ hx 2).second H.right_zone
  refine ⟨C,hC,fun e he i hi => ?_⟩
  have hu (x) (ht : x ∈ Icc (D i).a (D i).v) :
      let P := D i
      ‖P.star X δ e - P.w₀ - e • P.shift δ‖ ≤ C*e^2 ∧
      ‖P.A X δ e x - P.A₀ x - e • P.A₁ δ x‖ ≤ C*e^2 ∧
      |P.k x (P.star X δ e) 0 e - P.k₀ x - e*P.k₁ δ x| ≤ C*e^2 := by
    have hh := h e he (i,x) ⟨hi,ht⟩
    simp only [bundle,F.curve_eq hi hδ hx ht (H.in_right ⟨he.1.le,he.2⟩),
      F.curve_zero hi hδ ht,(F.curve_deriv hi hδ hx ht).deriv,Prod.mk_sub_mk,
      Prod.smul_mk,smul_eq_mul,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hh
    exact hh
  exact ⟨(hu _ (left_mem_Icc.mpr (R.base.entry i hi).order.le)).1,fun _ ht => (hu _ ht).2⟩

include F in
theorem first_bound (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ C > 0, ∀ i ∈ K, let P := D i
      ‖P.shift δ‖ ≤ C ∧ ∀ x ∈ Icc P.a P.v, ‖P.A₁ δ x‖ ≤ C ∧ |P.k₁ δ x| ≤ C := by
  obtain ⟨C,hC,h⟩ := (F.bundle_jet hδ hx 1).at_start le_rfl
  refine ⟨C,hC,fun i hi => ?_⟩
  have hu (x) (ht : x ∈ Icc (D i).a (D i).v) :
      let P := D i
      ‖P.shift δ‖ ≤ C ∧ ‖P.A₁ δ x‖ ≤ C ∧ |P.k₁ δ x| ≤ C := by
    have hh := h (i,x) ⟨hi,ht⟩ 0 ⟨neg_lt_zero.mpr H.radius,H.radius⟩
    simpa only [bundle,iteratedDeriv_one,(F.curve_deriv hi hδ hx ht).deriv,
      Prod.norm_def,max_le_iff,Real.norm_eq_abs] using hh
  exact ⟨(hu _ (left_mem_Icc.mpr (R.base.entry i hi).order.le)).1,fun _ ht => (hu _ ht).2⟩

include F in
theorem corrections_cont (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ContinuousOn ((D i).A₁ δ) (Icc (D i).a (D i).v) ∧
    ContinuousOn ((D i).k₁ δ) (Icc (D i).a (D i).v) := by
  have hd := (F.terminal_cd hi hδ (Stop.reflect_jet H.radius hx)).contDiffAt
    (H.zone.opened.mem_nhds (show 0 ∈ H.zone.params from ⟨neg_lt_zero.mpr H.radius,H.radius⟩))
  have hc : ContinuousOn (fun x => deriv (F.curve δ i x) 0) (Icc (D i).a (D i).v) := by
    intro x _
    apply ContinuousAt.continuousWithinAt
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply partial_smooth (g := fun _ => 0) _ contDiffAt_const
    exact R.gaugeValue_cd.contDiffAt.comp (x,0) (f := fun z : ℝ × ℝ =>
      address D i z.1 (F.terminal i δ z.2) 0 z.2)
      (contDiffAt_const.prodMk (contDiffAt_fst.prodMk
        ((hd.comp (x,0) (g := F.terminal i δ) (f := Prod.snd) contDiffAt_snd).prodMk
          (contDiffAt_const.prodMk contDiffAt_snd))))
  have he := hc.congr (g := fun x => ((D i).shift δ,(D i).A₁ δ x,(D i).k₁ δ x))
    (fun x ht => (F.curve_deriv hi hδ hx ht).deriv.symm)
  exact ⟨he.snd.fst,he.snd.snd⟩

include F in
theorem subexp (hδ : H.Tiny δ) (hx : Stop X H.r) (hη : 0 < η) :
    Small fun e => ∀ i ∈ K, let P := D i
      Evolves (P.A X δ e) e P.a P.v ∧ P.Normalized X δ e ∧
      OnPairs P.a P.v (fun s t => ‖P.V X δ e t s‖ ≤ Real.exp (η/e)) := by
  obtain ⟨C,_,h⟩ := F.increment hδ hx
  obtain ⟨r,hr,hb⟩ := R.base.subexp hη
  filter_upwards [R.base.norms hη,hb,ScaleLimit.mul_small C hr,
    Ioo_mem_nhdsGT (half_pos H.radius)] with e he hm hl hp i hi
  have ha := F.evolves hi hδ hx (H.in_right (Ioo_subset_Icc_self hp))
  exact ⟨ha,(he i hi).normalized ha,hm i hi _ ha (fun x ht =>
    ((h e ⟨hp.1,hp.2.le⟩ i hi).2 x ht).1.trans hl.le)⟩

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
