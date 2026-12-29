module

public import Statement
public import Proofs.AdjointSeries
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniqueness of arbitrary-order vector Taylor coefficients from right-hand estimates -/

set_option synthInstance.maxHeartbeats 180000
open Asymptotics
namespace Taylor
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g h : ℝ → E} {p q : ℝ → F} {j k m : ℕ} {e t r : ℝ}

theorem remainder (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) :
    (fun e => f e - trunc k (fun j => coeff j f) e) =o[𝓝[>] 0] fun e => e^k := by
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp
    ((hf.of_le (m := k) (by simp)).eventually (by simp))
  have hb := Metric.mem_ball_self (x := (0:ℝ)) hr
  have hu : UniqueDiffOn ℝ (Metric.ball (0:ℝ) r) := Metric.isOpen_ball.uniqueDiffOn
  have hh := taylor_isLittleO (n := k) (convex_ball _ _) hb
    (show ContDiffOn ℝ k f (Metric.ball 0 r) from fun _ he => (hd he).contDiffWithinAt)
  have hsub : 𝓝[>] (0:ℝ) ≤ 𝓝[Metric.ball 0 r] 0 :=
    nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))
  apply (hh.mono hsub).congr'
  · filter_upwards with e
    rw [taylor_within_apply,trunc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h := hf.of_le (m := j) (by simp)
    rw [coeff,iteratedDerivWithin_eq_iteratedDeriv hu h hb,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) h self_mem_Ici,sub_zero,
      smul_smul,mul_comm]
  simp

theorem cancel {u : E}
    (h : (fun e : ℝ => e^j • u) =o[𝓝[>] 0] fun e => e^j) : u = 0 := by
  by_contra hu
  have hp := norm_pos_iff.mpr hu
  obtain ⟨e,he,hh⟩ := (ScaleLimit.pos.and (h.def (half_pos hp))).exists
  rw [norm_smul,mul_comm _ ‖u‖] at hh
  exact (half_lt_self hp).not_ge (le_of_mul_le_mul_right hh
    (norm_pos_iff.mpr (pow_ne_zero _ he.ne')))

theorem all_coeff (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h : ∀ j ≤ k, (fun e => f e - g e) =o[𝓝[>] 0] fun e => e^j) :
    ∀ j ≤ k, coeff j f = coeff j g := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    apply sub_eq_zero.mp
    apply cancel (j := j)
    apply ((h _ hj).sub ((remainder hf j).sub (remainder hg j))).congr' _
      EventuallyEq.rfl
    have ht (e : ℝ) : ∑ i ∈ Finset.range j, e^i • coeff i f =
        ∑ i ∈ Finset.range j, e^i • coeff i g := by
      apply Finset.sum_congr rfl
      exact fun i hi => congrArg (e^i • ·)
        (ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hj))
    filter_upwards with e
    rw [trunc,trunc,Finset.sum_range_succ,Finset.sum_range_succ,ht,smul_sub]
    abel

structure Same (k : ℕ) (f g : ℝ → E) : Prop where
  left : ContDiffAt ℝ ∞ f 0
  right : ContDiffAt ℝ ∞ g 0
  match_coeff : ∀ j ≤ k, coeff j f = coeff j g

namespace Same

theorem self (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) : Same k f f :=
  ⟨hf,hf,fun _ _ => rfl⟩

theorem of_equal (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h : f =ᶠ[𝓝[≥] 0] g) (k : ℕ) : Same k f g :=
  ⟨hf,hg,fun _ _ => Adjoint.right_coeff h _⟩

theorem of_small (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h : ∀ j ≤ k, (fun e => f e - g e) =o[𝓝[>] 0] fun e => e^j) : Same k f g :=
  ⟨hf,hg,all_coeff hf hg h⟩

theorem of_exponential {C ξ : ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hp : 0 < ξ) (h : Small fun e => ‖f e - g e‖ ≤ C*Real.exp (-ξ/e)) (k : ℕ) : Same k f g := by
  apply of_small hf hg
  intro j _
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [ScaleLimit.pos,h,ScaleLimit.exponential hp (C/c) j] with e he hb hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc,Real.rpow_natCast,mul_comm _ c] at hn
  rw [Real.norm_of_nonneg (pow_nonneg he.le _)]
  exact hb.trans hn.le

theorem symm (h : Same k f g) : Same k g f :=
  ⟨h.right,h.left,fun _ hj => (h.match_coeff _ hj).symm⟩

theorem trans (h₁ : Same k f g) (h₂ : Same k g h) : Same k f h :=
  ⟨h₁.left,h₂.right,fun _ hj => (h₁.match_coeff _ hj).trans (h₂.match_coeff _ hj)⟩

theorem origin (h : Same k f g) : f 0 = g 0 := by simpa using h.match_coeff 0 (Nat.zero_le _)

theorem small (h : Same k f g) (hj : j ≤ k) :
    (fun e => f e - g e) =o[𝓝[>] 0] fun e => e^j := by
  apply ((remainder h.left j).sub (remainder h.right j)).congr' _ EventuallyEq.rfl
  filter_upwards with e
  have he : trunc j (fun i => coeff i f) e = trunc j (fun i => coeff i g) e :=
    Finset.sum_congr rfl (fun i hi => congrArg (e^i • ·)
      (h.match_coeff i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)))
  rw [he,sub_sub_sub_cancel_right]

end Same

end Taylor
end ReturnLaws
