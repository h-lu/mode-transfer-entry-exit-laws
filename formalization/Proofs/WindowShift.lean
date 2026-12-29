module

public import Statement
public import Proofs.WindowPhase
public import Proofs.WindowBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Upper and lower translates have a uniformly Lipschitz integrated difference -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def shift (Q : Param → ℝ → ℝ) (K : ℝ) (p : Param) (t : ℝ) :=
  Q (frozen p) t + K * p.2

def rootArea (Q : Param → ℝ → ℝ) (a b : ℝ) (p : Param) :=
  ∫ t in a..b, positiveRoot (Q p) t

def barrier (Q : Param → ℝ → ℝ) (K : ℝ) (p : Param) (t : ℝ) :=
  positiveRoot (shift Q K p) t - positiveRoot (shift Q (-K) p) t

theorem shift_zero (Q : Param → ℝ → ℝ) (K : ℝ) (p : Param) :
    shift Q K (frozen p) = Q (frozen p) := by
  ext t
  simp [shift,frozen]

theorem shift_profile (h : W.Family F) (K : ℝ) :
    Nonempty (Turning.Profile (shift (W.potential F) K) 0 W.a W.b) := by
  apply Turning.profile (l := W.l) (r := W.r)
  · rw [show shift (W.potential F) K 0 = W.potential F 0 from shift_zero _ _ 0]
    exact h.turns_zero
  intro t ht
  let π := fun p : Site => (frozen p.1,p.2)
  have hd : ContDiff ℝ ∞ π := (frozen_cd.comp contDiff_fst).prodMk contDiff_snd
  have hs := (h.potential_smooth ht).self_of_nhds.comp ((0:Param),t) (f := π) hd.contDiffAt
  have hm := hs.add ((contDiffAt_const (c := K)).mul contDiffAt_fst.snd)
  apply hm.congr_of_eventuallyEq
  filter_upwards with z
  simp only [Function.comp_def,Function.uncurry,shift,π]

theorem root_mono {Q R : ℝ → ℝ} (h : Q x ≤ R x) :
    positiveRoot Q x ≤ positiveRoot R x := Real.sqrt_le_sqrt (max_le_max h le_rfl)

theorem barrier_pos {Q : Param → ℝ → ℝ} {p : Param} (hK : 0 ≤ K) (hp : 0 ≤ p.2) (t : ℝ) :
    0 ≤ barrier Q K p t := by
  apply sub_nonneg.mpr
  apply root_mono
  unfold shift
  exact add_le_add_right (mul_le_mul_of_nonneg_right (neg_le_self hK) hp) _

theorem barrier_le {Q : Param → ℝ → ℝ} {p : Param} (hK : 0 ≤ K) (hp : 0 ≤ p.2)
    (he : |Q p t - Q (frozen p) t| ≤ K * p.2) :
    |positiveRoot (Q p) t - positiveRoot (Q (frozen p)) t| ≤ barrier Q K p t := by
  have hx := abs_le.mp he
  have hk := mul_nonneg hK hp
  have h₁ : positiveRoot (shift Q (-K) p) t ≤ positiveRoot (Q p) t :=
    root_mono (by unfold shift; linarith)
  have h₂ : positiveRoot (Q p) t ≤ positiveRoot (shift Q K p) t :=
    root_mono (by unfold shift; linarith)
  have h₃ : positiveRoot (shift Q (-K) p) t ≤ positiveRoot (Q (frozen p)) t :=
    root_mono (by unfold shift; linarith)
  have h₄ : positiveRoot (Q (frozen p)) t ≤ positiveRoot (shift Q K p) t :=
    root_mono (by unfold shift; linarith)
  unfold barrier
  rw [abs_le]
  constructor <;> linarith

namespace Family
variable (h : W.Family F)
include h

theorem barrier_integral (K : ℝ) :
    ∃ M > 0, ∀ᶠ p : Param in 𝓝 0,
      ContinuousOn (barrier (W.potential F) K p) (Icc W.a W.b) ∧
      (∫ t in W.a..W.b, barrier (W.potential F) K p t) ≤ M * |p.2| := by
  let Q := W.potential F
  obtain ⟨P⟩ := shift_profile h K
  obtain ⟨N⟩ := shift_profile h (-K)
  let D := fun p => rootArea (shift Q K) W.a W.b p - rootArea (shift Q (-K)) W.a W.b p
  have hd : ContDiffAt ℝ ∞ D 0 := P.growth.sub N.growth
  obtain ⟨C,U,hu,hc⟩ := (hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hu,frozen_limit.eventually hu,P.continuous,N.continuous] with p hp hf ha hb
  have h₁ := Turning.root_cont ha
  have h₂ := Turning.root_cont hb
  refine ⟨h₁.sub h₂,?_⟩
  have he : D (frozen p) = 0 := by simp only [D,rootArea,shift_zero,sub_self]
  have hh := hc.dist_le_mul _ hp _ hf
  rw [he,Real.dist_eq,sub_zero] at hh
  have hs : uIcc W.a W.b ⊆ Icc W.a W.b := by rw [uIcc_of_le h.span.le]
  rw [show (∫ t in W.a..W.b, barrier Q K p t) = D p from intervalIntegral.integral_sub
    (h₁.mono hs).intervalIntegrable (h₂.mono hs).intervalIntegrable]
  apply (le_abs_self _).trans (hh.trans _)
  simp only [frozen,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg p.2)]
  exact mul_le_mul_of_nonneg_right (by simp) (abs_nonneg _)

end Family

end Window
end ReturnLaws
