module

public import Statement
public import Proofs.ExteriorProjector
public import Proofs.DuoFrame
public import Proofs.Short

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Lifting a smooth spectral projection to a unit line on a whole interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Duo

def pair (p : ℝ → Line n) (t : ℝ) : Pair n := ((p t).r,(p t).l)

def Section (f : ℝ → Op n) (a b : ℝ) (p : ℝ → Line n) :=
  SmoothNear (pair p) (Icc a b) ∧ ∀ t ∈ Icc a b, Leader (f t) (absc (f t)) 0 ∧
    UnitLine (f t) (absc (f t)) (p t).r (p t).l

def dual : Vec n →L[ℝ] Row n := innerSL ℝ

theorem range_unit (ha : Leader A (absc A) 0) {v : Vec n} (hv : projector A v = v)
    (hn : ‖v‖ = 1) :
    UnitLine A (absc A) v ((dual v).comp (projector A)) := by
  have h := (unit_pair ha).1
  refine ⟨⟨?_,?_,?_⟩,hn⟩
  · rw [← hv]
    simp only [projector,outer,ContinuousLinearMap.smulRight_apply,map_smul,h.1]
    rw [smul_comm]
  · apply ContinuousLinearMap.ext
    intro x
    have hh : (unitPair A).2 (A x) = absc A • (unitPair A).2 x := DFunLike.congr_fun h.2.1 x
    simp only [projector,outer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      hh,smul_apply,smul_eq_mul,mul_smul,map_smul]
  rw [ContinuousLinearMap.comp_apply,hv]
  change ⟪v,v⟫ = 1
  rw [real_inner_self_eq_norm_sq,hn,one_pow]

def liftLine (J : ℝ → Op n) (y : ℝ → Vec n) (t : ℝ) : Line n :=
  let v := ‖y t‖⁻¹ • y t
  ⟨v,(dual v).comp (J t)⟩

theorem lift_cd {J : ℝ → Op n} {y : ℝ → Vec n} (hj : ContDiffAt ℝ ∞ J t)
    (hy : ContDiffAt ℝ ∞ y t) (hn : y t ≠ 0) :
    ContDiffAt ℝ ∞ (pair (liftLine J y)) t := by
  have hv := ((hy.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hy
  have hd : ContDiffAt ℝ ∞ (dual (n := n)) (‖y t‖⁻¹ • y t) := dual.contDiff.contDiffAt
  exact hv.prodMk ((hd.comp t (f := fun x => ‖y x‖⁻¹ • y x) hv).clm_comp hj)

theorem lift_section (hs : SmoothNear f (Icc a b)) (hab : a ≤ b)
    (hh : ∀ x ∈ Icc a b, Leader (f x) (absc (f x)) 0) : ∃ p, Section f a b p := by
  let J := fun t => projector (f t)
  have hp (t) (ht : t ∈ Icc a b) :
      ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ J u ∧ ∀ᶠ v in 𝓝 u, J v * J v = J v := by
    obtain ⟨φ,hφ⟩ := test_at (hh t ht)
    filter_upwards [hs.eventually ht,
      ((hs.at_point ht).continuousAt.eventually (tested_near hφ)).eventually_nhds] with u hu he
    exact ⟨(projector_cd he.self_of_nhds.1).comp u hu,he.mono fun _ hv => projector_sq hv.1⟩
  obtain ⟨l,hl,r,hr,hj⟩ := Duo.extend hab hp
  have hc : ContDiffOn ℝ ∞ (generator J) (Icc l r) :=
    fun t ht => (generator_cd (hj t ht).1).contDiffWithinAt
  have he := evolves_of_continuous hc.continuousOn 1
  have hsub : Icc a b ⊆ Ioo l r := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have ha := left_mem_Icc.mpr hab
  have ha' := Ioo_subset_Icc_self (hsub ha)
  let v := (unitPair (f a)).1
  let y := fun t => evol (generator J) 1 t a v
  have h₀ := unit_pair (hh a ha)
  have hd : ContDiffOn ℝ ∞ y (Ioo l r) :=
    (evol_cd (hc.mono Ioo_subset_Icc_self) he ha').clm_apply contDiffOn_const
  have hn (t) (ht : t ∈ Ioo l r) : y t ≠ 0 := by
    intro hz
    have hu := congrArg (evol (generator J) 1 a t) hz
    unfold y at hu
    rw [map_zero,← mul_apply_eq_comp,he.chain ha' (Ioo_subset_Icc_self ht) ha',he.self ha',
      one_apply_eq_self] at hu
    exact h₀.1.ne hu
  refine ⟨liftLine J y,⟨_,isOpen_Ioo,hsub,fun t ht =>
    (lift_cd (hj _ (Ioo_subset_Icc_self ht)).1
      (hd.contDiffAt (isOpen_Ioo.mem_nhds ht)) (hn t ht)).contDiffWithinAt⟩,?_⟩
  intro t ht
  have hc' := Duo.transport hc.continuousOn
    (fun u hx => ⟨(hj u hx).1.differentiableAt (by simp),(hj u hx).2⟩)
    ha' (Ioo_subset_Icc_self (hsub ht))
  have hx : J a v = v := by
    simp only [J,projector,outer,v,ContinuousLinearMap.smulRight_apply,h₀.1.2.2,one_smul]
  have hy : J t (y t) = y t := by
    unfold y
    rw [← mul_apply_eq_comp,hc',mul_apply_eq_comp,hx]
  refine ⟨hh t ht,range_unit (hh t ht) (v := ‖y t‖⁻¹ • y t) ?_ ?_⟩
  · rw [map_smul,show projector (f t) (y t) = _ from hy]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr (hn t (hsub ht)))]

end Window
end ReturnLaws
