module

public import Statement
public import Proofs.LateGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Division by the frozen scalar field, including the removable value -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}

/-- Hypotheses shared by the variation integrand and the quadratic clock residual. -/
structure Vanishing (S : Shot s) (V : Surface ℝ) (r K x : ℝ) : Prop where
  pos : 0 < K
  zero : V 0 x 0 = 0
  first_zero : first V x 0 = 0
  smooth : ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 2 (slice V 0) (x,m)
  lead : ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 2 (Surface.lead V) (x,m)
  bound : ∀ m ∈ Icc (0:ℝ) r, |deriv (V 0 x) m| ≤ K*m^S.D.p

namespace Vanishing
variable (h : Vanishing S V r K x)
include h

theorem diff (hm : m ∈ Icc (0:ℝ) r) : DifferentiableAt ℝ (V 0 x) m :=
  (partial_eq ((h.smooth _ hm).differentiableAt (by simp))).differentiableAt

theorem difference (ha : a ∈ Icc (0:ℝ) r) (hm : m ∈ Icc (0:ℝ) r) :
    |V 0 x m - V 0 x a| ≤ K * ((max a m)^S.D.p * |m-a|) := by
  have hi : uIcc a m ⊆ Icc 0 r := ordConnected_Icc.uIcc_subset ha hm
  have hh (z) (hz : z ∈ uIcc a m) : ‖deriv (V 0 x) z‖ ≤ K * (max a m)^S.D.p := by
    rw [Real.norm_eq_abs]
    exact (h.bound _ (hi hz)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hi hz).1 hz.2 _) h.pos.le)
  simpa only [Real.norm_eq_abs,mul_assoc] using
    (convex_uIcc a m).norm_image_sub_le_of_norm_deriv_le (fun _ hz => h.diff (hi hz)) hh
      left_mem_uIcc right_mem_uIcc

end Vanishing

namespace Column
variable (h : G.Column S r x)
include h

omit h in
theorem ratio (V : Surface ℝ) (ha : 0 < G.branch S x) :
    G.divided S V x (G.branch S x) = deriv (V 0 x) (G.branch S x) / G.unstable S x := by
  rw [divided,ite_eq_left ⟨rfl,ha⟩]

theorem cancel (V : Surface ℝ) (hm : m ∈ Ioc (0:ℝ) r) :
    G.divided S V x m * G.f S 0 x m = V 0 x m - V 0 x (G.branch S x) := by
  by_cases he : m = G.branch S x
  · rw [he,h.vanishes,mul_zero,sub_self]
  rw [divided,ite_eq_right (fun hh => he hh.1),div_mul_cancel₀ _ (h.ne hm he)]

theorem slope_form (V : Surface ℝ) (ha : 0 < G.branch S x) :
    G.divided S V x = fun m =>
      dslope (V 0 x) (G.branch S x) m / dslope (G.f S 0 x) (G.branch S x) m := by
  funext m
  by_cases he : m = G.branch S x
  · rw [he,ratio V ha,dslope_same,dslope_same,h.rate ha]
  rw [divided,ite_eq_right (fun hh => he hh.1),dslope_of_ne _ he,dslope_of_ne _ he,
    slope_def_field,slope_def_field,h.vanishes,sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr he)]

theorem continuous_root (hv : Vanishing S V r K x) (ha : 0 < G.branch S x) :
    ContinuousAt (G.divided S V x) (G.branch S x) := by
  rw [h.slope_form V ha]
  exact (continuousAt_dslope_same.mpr (hv.diff h.mem)).div
    (continuousAt_dslope_same.mpr (h.toPositive.f_derivative h.mem).differentiableAt)
    (by rw [dslope_same,h.rate ha]; exact (h.rate_pos ha).ne')

theorem continuous (hv : Vanishing S V r K x) (hm : m ∈ Ioc (0:ℝ) r) :
    ContinuousAt (G.divided S V x) m := by
  by_cases he : m = G.branch S x
  · subst m; exact h.continuous_root hv hm.1
  have hi := Ioc_subset_Icc_self hm
  have hd := (((hv.diff hi).continuousAt.sub (continuousAt_const
    (y := V 0 x (G.branch S x)))).div (h.toPositive.f_derivative hi).continuousAt (h.ne hm he))
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds he] with y hy
  rw [divided,ite_eq_right (fun hh => hy hh.1),Pi.div_apply,Pi.sub_apply]

theorem uniform (hv : Vanishing S V r K x) (hk : 0 < κ) (hl : κ ≤ 1)
    (hm : m ∈ Ioc (0:ℝ) r) (ha : κ * G.branch S x ≤ m) :
    |G.divided S V x m| ≤ K / (κ * (S.D.c/2)) := by
  have hc := mul_pos hk (half_pos h.pos)
  have hK := hv.pos
  by_cases he : m = G.branch S x
  · subst m
    rw [ratio V hm.1,abs_div,abs_of_pos (h.rate_pos hm.1)]
    apply (div_le_div_iff₀ (h.rate_pos hm.1) hc).mpr
    have hp : (1:ℝ) ≤ S.D.p := by exact_mod_cast h.order
    have hh : κ * (S.D.c/2) ≤ G.strength S x (G.branch S x) := by
      have hh := (h.strength _ h.mem).1
      have := mul_le_mul_of_nonneg_right (hl.trans hp) h.pos.le
      linarith
    rw [h.eigen,← mul_assoc K]
    exact mul_le_mul (hv.bound _ h.mem) hh hc.le (mul_nonneg hK.le (pow_nonneg hm.1.le _))
  rw [divided,ite_eq_right (fun hh => he hh.1),abs_div]
  have hi := Ioc_subset_Icc_self hm
  apply (div_le_div_iff₀ (abs_pos.mpr (h.ne hm he)) hc).mpr
  calc
    _ ≤ K*((max (G.branch S x) m)^S.D.p * |m-G.branch S x|) * (κ*(S.D.c/2)) :=
      mul_le_mul_of_nonneg_right (hv.difference h.mem hi) hc.le
    _ = K*(κ*(S.D.c/2)*((max (G.branch S x) m)^S.D.p * |m-G.branch S x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.force hi hk ha hl) hK.le

theorem upper (hv : Vanishing S V r K x) (hm : m ∈ Ioc (0:ℝ) r)
    (ha : G.branch S x ≤ m) :
    |G.divided S V x m| ≤ K / (S.D.c/2) := by
  simpa only [one_mul] using h.uniform hv zero_lt_one le_rfl hm (by simpa using ha)

end Column
end Graph
end ReturnLaws
