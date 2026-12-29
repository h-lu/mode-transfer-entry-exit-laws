module

public import Statement
public import Proofs.ContactExclusion
public import Proofs.CellRoot

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates on the slow logarithm of the physical modulation -/

theorem jet_bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {f : ℝ → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, JetClose j f g x) :
    ∃ K > 0, Small fun e => ∀ x ∈ Icc a b, ContDiffAt ℝ j (f e) x ∧
      ∀ i ≤ j, ‖iteratedDeriv i (f e) x‖ ≤ K := by
  apply compact_bound isCompact_Icc
  · exact fun _ _ _ _ hle _ h' => ⟨h'.1,fun i hi => (h'.2 i hi).trans hle⟩
  intro x hx
  have hh (i : Fin (j+1)) := ((h _ hx).bounded (i := i) (by omega)).bound
  choose C hC using hh
  obtain ⟨K,hK⟩ := (finite_range C).bddAbove
  refine ⟨K,?_⟩
  filter_upwards [(h _ hx).regular,eventually_all.mpr hC] with z hz ht
  refine ⟨hz,?_⟩
  intro i hi
  have hi' := ht ⟨i,by omega⟩
  rw [norm_one,mul_one] at hi'
  exact hi'.trans (hK (mem_range_self _))

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def integrated (P : Contact d) (n : ℕ) (t : ℝ) := ∫ x in P.b..P.X n t, P.transport x

structure LogData (P : Contact d) (n : ℕ) (T e M : ℝ) : Prop where
  order : 2 ≤ n
  pos : 0 < T
  small : 0 < e
  large : 1 ≤ M
  zero : P.logR n e 0 = 0
  smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ n (P.logR n e) t
  bound : ∀ j ≤ n, ∀ t ∈ Icc (-T) T, |iteratedDeriv j (P.logR n e) t| ≤ M
  slope : |deriv (P.logR n e) 0 - P.transport P.b| ≤ M*e

namespace Regular
variable (h : P.Regular n)
include h

theorem log_close (hc : P.Controlled) (ht : P.Coordinate n T (P.X n))
    (hx : x ∈ Icc (-T) T) (j : ℕ) : JetClose j (P.logR n) (P.integrated n) x := by
  have h₀ := h.R_close hc ht hx j
  have hl := h₀.map (H := Real.log) (contDiffAt_id.log (Real.exp_ne_zero _))
  refine hl.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun y => ?_)
  exact Real.log_exp _

theorem integrated_deriv (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) :
    deriv (P.integrated n) 0 = P.transport P.b := by
  have h₁ := (primitive_near (h.transport_cd h.center)
    (h.transport_integrable h.center h.center)).self_of_nhds
  have h₂ : HasDerivAt (P.X n) 1 0 := by
    rw [← ht.2.2.1]
    exact ((ht.1.at_point (show (0:ℝ) ∈ Icc (-T) T from
      ⟨neg_nonpos.mpr hT.le,hT.le⟩)).differentiableAt (by simp)).hasDerivAt
  have h₃ : HasDerivAt (fun y => ∫ x in P.b..y, P.transport x)
      (P.transport P.b) (P.X n 0) := by rw [ht.2.1]; exact h₁
  exact (h₃.comp 0 h₂).deriv.trans (mul_one _)


theorem log_data (hc : P.Controlled) (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) :
    ∃ M ≥ 1, Small fun e => P.LogData n T e M := by
  have h₀ : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  obtain ⟨K,_,hk⟩ := jet_bounded (a := -T) (b := T) (fun _ hx => h.log_close hc ht hx n)
  obtain ⟨C,_,hs⟩ := tube_bound (h.log_close hc ht h₀ 1).diff.value
  have hs' : Small fun e => |deriv (P.logR n e) 0 - P.transport P.b| ≤ C*e := by
    filter_upwards [hs.curry] with e he
    simpa only [h.integrated_deriv hT ht,Real.norm_eq_abs] using he.self_of_nhds
  obtain ⟨_,_,hh⟩ := h.height hc zero_lt_one hT ht 0
  let M := max 1 (max K C)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M,hM,?_⟩
  filter_upwards [hk,hs',hh,ScaleLimit.pos] with e he h₁ h₂ h₃
  refine ⟨h.order,hT,h₃,hM,by rw [logR,h₂.2.2.2.1,Real.log_one],
    fun t ht => (he _ ht).1,?_,h₁.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) h₃.le)⟩
  intro i hi t hx
  rw [← Real.norm_eq_abs]
  exact ((he _ hx).2 _ hi).trans ((le_max_left _ _).trans (le_max_right _ _))

end Regular

namespace LogData
variable (h : P.LogData n T e M)
include h

theorem center : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩
theorem value (hx : t ∈ Icc (-T) T) : |P.logR n e t| ≤ M :=
  by simpa using h.bound 0 (Nat.zero_le _) _ hx

theorem f_cd (δ : ℝ) (ht : t ∈ Icc (-T) T) : ContDiffAt ℝ n (P.f n δ e) t := by
  have hh := h.smooth t ht
  unfold f
  fun_prop

theorem top (δ : ℝ) (ht : t ∈ Icc (-T) T) :
    iteratedDeriv n (P.f n δ e) t =
      n.factorial * P.α n + e * iteratedDeriv n (P.logR n e) t := by
  have hn := h.order
  have hh := h.smooth t ht
  unfold f
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul _ (by fun_prop),
    iteratedDeriv_const_mul e (by fun_prop),
    iteratedDeriv_const_add (by omega),iteratedDeriv_pow,Nat.descFactorial_self,
    Nat.sub_self,pow_zero,mul_one,mul_comm]


theorem cell (δ : ℝ) (h₀ : 0 < |n.factorial * P.α n|)
    (he : M*e ≤ |n.factorial * P.α n| /2)
    (he' : 2*M / |n.factorial * P.α n| * e < 1) :
    Cell.Data n (P.α n) T (2*M / |n.factorial * P.α n| * e) (P.f n δ e) := by
  let A : ℝ := n.factorial * P.α n
  have hM := zero_lt_one.trans_le h.large
  have hx := h.small
  have hb (t) (ht : t ∈ Icc (-T) T) :
      |A - iteratedDeriv n (P.f n δ e) t| ≤ M*e := by
    rw [h.top δ ht]
    unfold A
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos hx,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.bound _ le_rfl _ ht) hx.le
  have hl (t) (ht : t ∈ Icc (-T) T) :
      |A|/2 ≤ |iteratedDeriv n (P.f n δ e) t| := by
    change M*e ≤ |A|/2 at he
    linarith only [he,hb t ht,abs_sub_abs_le_abs_sub A (iteratedDeriv n (P.f n δ e) t)]
  refine ⟨h.order,fun _ ht => h.f_cd δ ht,fun _ ht =>
    abs_pos.mp ((half_pos h₀).trans_le (hl _ ht)),?_,by positivity,he'⟩
  intro t ht
  refine (hb _ ht).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hl _ ht) (by positivity)))
  unfold A
  field_simp
  exact le_rfl

theorem log_deriv (ht : t ∈ Icc (-T) T) :
    HasDerivAt (P.logR n e) (deriv (P.logR n e) t) t :=
  ((h.smooth t ht).differentiableAt (by have := h.order; simp; omega)).hasDerivAt

theorem log_lip (ht : t ∈ Icc (-T) T) (hu : u ∈ Icc (-T) T) :
    |P.logR n e u - P.logR n e t| ≤ M * |u-t| := by
  have hh := (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le
    (f := P.logR n e) (fun x hx => (h.log_deriv hx).differentiableAt)
    (show ∀ x ∈ Icc (-T) T, ‖deriv (P.logR n e) x‖ ≤ M from fun x hx =>
      by simpa using h.bound 1 (by have := h.order; omega) _ hx) ht hu
  simpa using hh

theorem log_linear (ht : t ∈ Icc (-T) T) :
    |P.logR n e t| ≤ M*|t| := by
  simpa only [h.zero,sub_zero] using h.log_lip h.center ht

end LogData
end Contact
end ReturnLaws
