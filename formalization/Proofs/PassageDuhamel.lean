module

public import Statement
public import Proofs.CutAction
public import Proofs.EntryTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Variation of constants with an integrable normalization and continuous physical coefficients -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {A : ℝ → Op n} {f : ℝ → Vec n} {g : ℝ → ℝ}

def weighted (e : ℝ) (g : ℝ → ℝ) (Y : ℝ → Vec n) (x : ℝ) :=
  Real.exp (-g x/e) • Y x

def Driven (A : ℝ → Op n) (e a b : ℝ) (Y f : ℝ → Vec n) :=
  ContinuousOn A (Icc a b) ∧ ContinuousOn f (Icc a b) ∧
    ∀ x ∈ Icc a b, HasDerivAt Y ((1/e) • (A x (Y x) + f x)) x

namespace Driven
variable (h : Driven A e a b Y f)
include h

theorem restrict (hs : Icc s t ⊆ Icc a b) : Driven A e s t Y f :=
  ⟨h.1.mono hs,h.2.1.mono hs,fun _ hx => h.2.2 _ (hs hx)⟩

theorem cont : ContinuousOn Y (Icc a b) :=
  fun _ hx => (h.2.2 _ hx).continuousAt.continuousWithinAt

theorem deriv (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u => evol A e t u (Y u)) ((1/e) • evol A e t x (f x)) (Icc a b) x := by
  apply ((evol_reverse h.1 e hx ht).clm_apply (h.2.2 _ hx).hasDerivWithinAt).congr_deriv
  rw [neg_apply,smul_apply,map_smul,map_add,smul_add,
    mul_apply_eq_comp,neg_add_cancel_left]

theorem solution (hab : a ≤ b) :
    Y b - evol A e b a (Y a) = (1/e) • ∫ t in a..b, evol A e b t (f t) := by
  have hb := right_mem_Icc.mpr hab
  have hc := evol_reverse_cont h.1 e hb
  have hd := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hc.clm_apply h.cont)
    (f' := fun x => (1/e) • evol A e b x (f x)) (fun x hx =>
      ((h.deriv hb (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (((continuousOn_const (c := 1/e)).smul (hc.clm_apply h.2.1)).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_smul,(evolves_of_continuous h.1 e).self hb] at hd
  exact hd.symm

variable {p : ℝ → ℝ}

omit h in
theorem recenter (hs : p b - p a = ∫ x in a..b, g x) (v : Vec n) :
    normEvol A g e b a (Real.exp (-p a/e) • v) = Real.exp (-p b/e) • evol A e b a v := by
  rw [normEvol,← hs,smul_apply,map_smul,smul_smul,← Real.exp_add,← add_div]
  ring_nf

theorem normalized (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, p b - p t = ∫ x in t..b, g x) :
    weighted e p Y b - normEvol A g e b a (weighted e p Y a) =
      (1/e) • ∫ t in a..b, normEvol A g e b t (weighted e p f t) := by
  have hi : (∫ t in a..b, normEvol A g e b t (weighted e p f t)) =
      ∫ t in a..b, Real.exp (-p b/e) • evol A e b t (f t) :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun _ ht =>
      recenter (hs _ (Ioo_subset_Icc_self ht)) _
  rw [weighted,weighted,recenter (hs _ (left_mem_Icc.mpr hab)),← smul_sub,h.solution hab,hi,
    intervalIntegral.integral_smul,smul_comm]

theorem uniform (hab : a ≤ b) (he : 0 < e)
    (hs : ∀ t ∈ Icc a b, p b - p t = ∫ x in t..b, g x)
    (hu : ∀ t ∈ Icc a b, ‖normEvol A g e b t (weighted e p f t)‖ ≤ C) :
    ‖weighted e p Y b - normEvol A g e b a (weighted e p Y a)‖ ≤
      (1/e)*(C*(b-a)) := by
  rw [h.normalized hab hs,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := C) (f := fun t => normEvol A g e b t (weighted e p f t))
    (by rw [uIoc_of_le hab]; exact fun _ ht => hu _ (Ioc_subset_Icc_self ht))
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hb

theorem decreasing (hab : a ≤ b) (he : 0 < e) (hη : 0 < η) (hC : 0 ≤ C)
    (hs : ∀ t ∈ Icc a b, p b - p t = ∫ x in t..b, g x)
    (hu : ∀ t ∈ Icc a b, ‖normEvol A g e b t (weighted e p f t)‖ ≤
      C*Real.exp (-η*((t-a)/e))) :
    ‖weighted e p Y b - normEvol A g e b a (weighted e p Y a)‖ ≤ C/η := by
  let G := fun t => normEvol A g e b t (weighted e p f t)
  let t := (b-a)/e
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) he.le
  have hf := Layer.affine G a he t
  rw [show a+e*t=b by unfold t; rw [mul_div_cancel₀ _ he.ne',add_sub_cancel]] at hf
  rw [h.normalized hab hs,one_div,← hf,intervalIntegral.integral_of_le ht]
  have hw (s) (hh : s ∈ Ioc 0 t) : ‖G (a+e*s)‖ ≤ C * Real.exp (-η*s) := by
    have hb := (le_div_iff₀ he).mp hh.2
    have hz := hu (a+e*s) ⟨le_add_of_nonneg_right (mul_pos he hh.1).le,by linarith⟩
    rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ he.ne'] at hz
  have hsub : Ioc 0 t ⊆ Ici (0:ℝ) := fun _ hz => hz.1.le
  have hi := Layer.exp_integrable hη 0 C
  apply (norm_integral_le_of_norm_le (hi.mono_set hsub)
    ((ae_restrict_mem measurableSet_Ioc).mono hw)).trans
  apply le_trans (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_pos _).le)
    (Eventually.of_forall fun _ => @hsub _))
  rw [Layer.exp_integral hη,mul_zero,Real.exp_zero,mul_one]

end Driven

theorem Rate.S_diff (h : P.Rate e η) (hs : s ∈ Icc P.a P.v) (ht : t ∈ Icc P.a P.v) :
    P.S t - P.S s = ∫ x in s..t, P.lam x := by
  rw [S,S,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
    (h.lam_section (left_mem_Icc.mpr h.ordered) hs) (h.lam_section hs ht)]

end Passage
end ReturnLaws
