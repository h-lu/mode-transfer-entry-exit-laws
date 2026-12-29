module

public import Statement
public import Proofs.Abscissa
public import Proofs.StableRobust
public import Proofs.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Frozen metrics on short subintervals without a spectral gap -/

set_option synthInstance.maxHeartbeats 160000
open Metric
variable {n : ℕ} {A : ℝ → Op n} {B : Op n} {g : ℝ → ℝ}
    {a b s t e K L η : ℝ}

namespace Lyapunov

theorem compact_frozen {E : Type} [TopologicalSpace E] {S : Set E} {B : E → Op n}
    (hs : IsCompact S) (hb : ContinuousOn B S) (hh : ∀ z ∈ S, Below (B z) 0) :
    ∃ K ≥ 1, ∀ z ∈ S, ∀ a b, Control (fun _ => B z) a b K := by
  have hc : ContinuousOn (fun t => form (B t)) S :=
    fun t ht => (smooth (hh t ht)).continuousAt.comp_continuousWithinAt (hb t ht)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  obtain ⟨c,hc₀,hc₁⟩ := compact_lower hs hb hh
  let K := max (max 1 M) (1/c)
  have hK : 1 ≤ K := (le_max_left _ M).trans (le_max_left _ _)
  refine ⟨K,hK,fun z hz a b => ⟨hK,fun _ _ => hh z hz,
    fun _ _ => differentiableAt_const _,fun _ _ => (hM _ hz).trans
      ((le_max_right _ _).trans (le_max_left _ _)),?_,?_⟩⟩
  · intro x _
    change ‖deriv (fun _ : ℝ => form (B z)) x‖ ≤ K
    rw [deriv_const,norm_zero]
    exact zero_le_one.trans hK
  intro _ _ y
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 1/c ≤ K from le_max_right _ _)
    (nonnegative (hh z hz) y))
  rw [one_div,le_inv_mul_iff₀ hc₀]
  exact hc₁ z hz y

theorem Ready.bounded (h : Ready (fun _ => B) s t e K)
    (ha : Evolves A e a b) (hg : ContinuousOn g (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hv : ∀ x ∈ Icc s t, ‖A x - g x • 1 - B‖ ≤ tolerance K) :
    ‖normEvol A g e t s‖ ≤ 2*K := by
  have hk := h.1.pos
  have hi := Icc_subset_Icc hs.1 ht.2
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let f := fun x => normEvol A g e x s v
  have hd : Driven (fun _ => B) (fun x => A x-g x • 1) f (fun _ => 0) s t e K := by
    refine ⟨?_,hv⟩
    intro x hx
    have hx' := (normEvol_forward ha hg (hi hx) hs).clm_apply
      (hasDerivWithinAt_const x (Icc a b) v)
    simpa only [f,map_zero,add_zero,smul_apply,mul_apply_eq_comp]
      using hx'.mono hi
  have hw : Guard (fun _ => 1) s t e K := ⟨fun _ _ => one_pos,Envelope.const hk zero_le_one⟩
  have h₀ : ‖f s‖ ≤ ‖v‖*1 := by simp [f,normEvol,ha.self hs]
  have hi' := h.robust hd hw (norm_nonneg v) (le_refl 0) h₀
    (fun _ _ => by simp) (right_mem_Icc.mpr ht.1)
  simpa only [response,mul_zero,add_zero,mul_one,mul_assoc] using hi'

end Lyapunov

def buffered (η : ℝ) (A : Op n) := A - (absc A+η) • 1

theorem buffered_below (hη : 0 < η) (A : Op n) : Below (buffered η A) 0 := by
  intro z hz
  have hh := re_le_absc ((spectral_shift _ _ _).mp hz)
  rw [Complex.add_re,Complex.ofReal_re] at hh
  linarith

theorem buffered_cont (hn : 0 < n) (η : ℝ) : Continuous (buffered (n := n) η) :=
  continuous_id'.sub (((absc_continuous hn).add continuous_const).smul continuous_const)

theorem dyadic_map_bound {V : ℝ → ℝ → Op n} {r M : ℝ}
    (chain : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ y ∈ Icc s t, V t y * V y s = V t s)
    (hm : 0 ≤ M)
    (step : OnPairs a b fun s t => t-s ≤ r → ‖V t s‖ ≤ M) (j : ℕ) :
    OnPairs a b fun s t => t-s ≤ 2^j*r → ‖V t s‖ ≤ M^(2^j) := by
  induction j with
  | zero => simpa using step
  | succ j ih =>
    intro s hs t ht hst
    let y := (s+t)/2
    have hy : y ∈ Icc s t := by
      dsimp [y]
      constructor <;> linarith only [ht.1]
    have hy' := hy.2.trans ht.2
    have ha := ih s hs y ⟨hy.1,hy'⟩ (by
      dsimp only [y]; rw [pow_succ] at hst; linarith only [hst])
    have hb := ih y ⟨hs.1.trans hy.1,hy'⟩ t ⟨hy.2,ht.2⟩ (by
      dsimp only [y]; rw [pow_succ] at hst; linarith only [hst])
    rw [← chain s hs t ht y hy,pow_succ,pow_mul,sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hb ha (norm_nonneg _) (pow_nonneg hm _))

namespace Lyapunov

theorem local_frozen {E : Type} [PseudoMetricSpace E] {S : Set E} {H : E → Op n}
    (hs : IsCompact S) (hb : ContinuousOn H S) (hh : ∀ z ∈ S, Below (H z) 0) :
    ∃ K ≥ 1, ∃ r > 0, Small fun e =>
      (∀ z ∈ S, ∀ a b, Ready (fun _ => H z) a b e K) ∧
      (∀ z ∈ S, ∀ w ∈ S, dist z w ≤ r → ‖H z - H w‖ ≤ tolerance K/2) := by
  obtain ⟨K,hK,hc⟩ := compact_frozen hs hb hh
  have hp := one_pos.trans_le hK
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hb) _ (half_pos (tolerance_pos hp))
  refine ⟨K,hK,r/2,half_pos hr,?_⟩
  filter_upwards [ScaleLimit.pos,ScaleLimit.mul_small (K+2*K*K)
    (by norm_num : (0:ℝ) < 1/4)] with e he hu
  refine ⟨fun _ hz _ _ => ⟨hc _ hz _ _,he,by rw [mul_comm]; exact hu.le⟩,?_⟩
  intro z hz w hw hw'
  rw [← dist_eq_norm]
  exact (hd z hz w hw (hw'.trans_lt (half_lt_self hr))).le

end Lyapunov
end ReturnLaws
