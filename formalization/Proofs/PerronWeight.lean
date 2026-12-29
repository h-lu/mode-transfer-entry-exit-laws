module

public import Statement
public import Proofs.PerronSplit
public import Proofs.BoundedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A single kernel bound for the weighted spaces of every required order -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}

def window (ν s : ℝ) := Real.exp (-ν*|s|)

theorem window_integral (hν : 0 < ν) :
    Integrable (window ν) ∧ ∫ s, window ν s = 2/ν := by
  have he : EqOn (window ν) (fun s => Real.exp (ν*s)) (Iic 0) := by
    intro s hs
    rw [window,abs_of_nonpos hs,neg_mul_neg]
  have hf : EqOn (window ν) (fun s => Real.exp (-ν*s)) (Ioi 0) := by
    intro s hs
    rw [window,abs_of_pos hs]
  have hu : IntegrableOn (window ν) (Iic 0) :=
    (integrableOn_exp_mul_Iic hν 0).congr_fun he.symm measurableSet_Iic
  have hv : IntegrableOn (window ν) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hν) 0).congr_fun hf.symm measurableSet_Ioi
  have hd : Disjoint (Iic (0:ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun _ hu hv => (show (0:ℝ) < _ from hv).not_ge hu
  refine ⟨integrableOn_univ.mp ((Iic_union_Ioi (a := (0:ℝ))) ▸ integrableOn_union.mpr ⟨hu,hv⟩),?_⟩
  rw [← setIntegral_univ,← Iic_union_Ioi (a := (0:ℝ)),setIntegral_union hd measurableSet_Ioi hu hv,
    setIntegral_congr_fun measurableSet_Iic he,setIntegral_congr_fun measurableSet_Ioi hf,
    integral_exp_mul_Iic hν,integral_exp_mul_Ioi (neg_neg_of_pos hν)]
  simp only [mul_zero,Real.exp_zero]; ring

def weight (ν : ℝ) (j : ℕ) (s : ℝ) := Real.exp ((max 1 (j:ℝ))*ν*s)

theorem weight_pos (ν : ℝ) (j : ℕ) (s : ℝ) : 0 < weight ν j s := Real.exp_pos _

theorem weight_pow (hj : 1 ≤ j) : weight ν j t = Real.exp (ν*t)^j := by
  rw [weight,max_eq_right (by exact_mod_cast hj : (1:ℝ) ≤ j),mul_assoc,Real.exp_nat_mul]

@[simp] theorem wzero (ν t : ℝ) : weight ν 0 t = Real.exp (ν*t) := by simp [weight]

theorem one_le_weight (hν : 0 < ν) (ht : 0 ≤ t) (j : ℕ) : 1 ≤ weight ν j t :=
  Real.one_le_exp_iff.mpr (by positivity)

namespace Split

def green (H : Split n) (t s : ℝ) : Op n := if s ≤ t then -H.P else H.kernel (s-t)

theorem green_meas (H : Split n) (t : ℝ) : StronglyMeasurable (H.green t) :=
  StronglyMeasurable.ite measurableSet_Iic stronglyMeasurable_const
    (H.kernel_cont.comp (continuous_id'.sub continuous_const)).stronglyMeasurable

structure Margin (H : Split n) (k : ℕ) (ν C : ℝ) : Prop where
  degree : 1 ≤ k
  pos : 0 < ν
  large : 1 ≤ C
  proj : ‖H.P‖ ≤ C
  fade : ∀ t ≥ 0, ‖H.kernel t‖ ≤ C*Real.exp (-((k:ℝ)+1)*ν*t)

theorem margin (H : Split n) (hk : 1 ≤ k) : ∃ ν C, H.Margin k ν C := by
  obtain ⟨M,hM,σ,hσ,hs⟩ := H.decay
  refine ⟨σ/(k+1),max (max 1 ‖H.P‖) M,hk,by positivity,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro t ht
  rw [neg_mul,mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
  exact (hs _ ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)


variable {H : Split n}

theorem Margin.green_bound (h : H.Margin k ν C) (hj : j ≤ k) (s t : ℝ) :
    ‖H.green t s‖ * weight ν j s ≤ C * weight ν j t * window ν (s-t) := by
  have hp := h.pos
  have hc := one_pos.trans_le h.large
  let u := max 1 (j:ℝ)
  have hu : u ≤ k := max_le (by exact_mod_cast h.degree) (by exact_mod_cast hj)
  have hv : 1 ≤ u := le_max_left _ _
  rw [green,weight,weight,window,mul_assoc C,← Real.exp_add]
  split_ifs with he
  · rw [norm_neg,abs_of_nonpos (sub_nonpos.mpr he)]
    apply mul_le_mul h.proj _ (Real.exp_pos _).le hc.le
    rw [Real.exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hv)
      (mul_nonneg hp.le (sub_nonneg.mpr he))]
  have he' := sub_nonneg.mpr (le_of_not_ge he)
  rw [abs_of_nonneg he']
  apply le_trans (mul_le_mul_of_nonneg_right (h.fade _ he') (Real.exp_pos _).le)
  rw [mul_assoc C,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hp.le he')]

end Split

def gain (ν C : ℝ) := 2*C/ν
def major (ν C D : ℝ) (j : ℕ) (t s : ℝ) := D*C*weight ν j t*window ν (s-t)

theorem major_integral (hν : 0 < ν) (hC : 0 ≤ C) (hD : 0 ≤ D) (j : ℕ) (t : ℝ) :
    IntegrableOn (major ν C D j t) (Ioi 0) ∧
      (∫ s in Ioi 0, major ν C D j t s) ≤ gain ν C * D * weight ν j t := by
  have hi : Integrable (major ν C D j t) :=
    ((window_integral hν).1.comp_sub_right t).const_mul _
  refine ⟨hi.integrableOn,?_⟩
  have hn : 0 ≤ᵐ[volume] major ν C D j t :=
    Eventually.of_forall fun s => mul_nonneg (mul_nonneg (mul_nonneg hD hC)
      (weight_pos _ _ _).le) (Real.exp_pos _).le
  apply (setIntegral_le_integral hi hn).trans
  unfold major gain
  rw [integral_const_mul,integral_sub_right_eq_self,(window_integral hν).2]
  exact le_of_eq (by ring)

theorem Split.Margin.majorize {H : Split n} (h : H.Margin k ν C) (hj : j ≤ k)
    (hD : 0 ≤ D) (t s : ℝ) :
    ‖H.green t s‖ * (D * weight ν j s) ≤ major ν C D j t s := by
  rw [major,mul_left_comm, mul_assoc D C, mul_assoc D]
  exact mul_le_mul_of_nonneg_left (h.green_bound hj _ _) hD

end Perron
end ReturnLaws
