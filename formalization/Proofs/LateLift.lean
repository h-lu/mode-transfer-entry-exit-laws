module

public import Statement
public import Proofs.LateChannel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Strictly increasing rescaled amplitude for each stopped shot -/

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

def multiplier (H x : ℝ) := Real.exp ((H+1)*x)

def lifted (H : ℝ) (g : ℝ → ℝ) (x : ℝ) := multiplier H x * g x

theorem mult_pos (H x : ℝ) : 0 < multiplier H x := Real.exp_pos _

theorem mult_cont (H : ℝ) : Continuous (multiplier H) := by unfold multiplier; fun_prop

theorem mult_mono (hH : 0 < H) : Monotone (multiplier H) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

theorem lift_cont (H : ℝ) (hg : ContinuousAt g x) : ContinuousAt (lifted H g) x :=
  (mult_cont _).continuousAt.mul hg

theorem lift_deriv (H : ℝ) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (lifted H g)
      (multiplier H x * (deriv g x + (H+1)*g x)) x := by
  apply ((((hasDerivAt_id' x).const_mul (H+1)).exp).fun_mul hg.hasDerivAt).congr_deriv
  unfold multiplier
  ring

theorem Column.power (h : G.Column S r x) (hm : m ≤ r) (ha : G.branch S x < m) :
    S.D.c/2*(m-G.branch S x)^(S.D.p+1) ≤ G.f S 0 x m := by
  have hp := h.mem.1.trans_lt ha
  have hh := h.force (show m ∈ Icc 0 r from ⟨hp.le,hm⟩) zero_lt_one (by simpa using ha.le) le_rfl
  rw [max_eq_right ha.le,one_mul,abs_of_pos (h.above hm ha),abs_of_pos (sub_pos.mpr ha)] at hh
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_self _ h.mem.1) _) (sub_nonneg.mpr ha.le))
    (half_pos h.pos).le).trans hh

theorem Channel.arc (h : G.Channel S r T H) (ht : t ∈ Icc 0 T) :
    Arc (lifted H (G.branch S)) S.D.P.b (S.D.X t) := by
  have hi : Icc S.D.P.b (S.D.X t) ⊆ Icc S.D.P.b (S.D.X T) :=
    Icc_subset_Icc_right (h.coord ht).2
  refine ⟨(h.coord ht).1,fun _ hx => (lift_cont H (h.strip.branch _ (hi hx))).continuousWithinAt,?_⟩
  intro x hx
  have hu : x ∈ Ioc S.D.P.b (S.D.X T) := ⟨hx.1,hx.2.le.trans (h.coord ht).2⟩
  have hh := lift_deriv H ((h.strip.smooth x hu).differentiableAt one_ne_zero)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  have hp := h.pos
  exact mul_pos (mult_pos _ _) (add_pos (h.strip.increasing _ hu)
    (mul_pos (by positivity) (h.strip.positive _ hu)))

namespace Traverse
variable (h : G.Traverse S r T H e d t)
include h

theorem rise (hx : x ∈ Icc S.left (S.D.X t)) :
    G.f S 0 x (S.m e d x)/e < deriv (S.m e d) x + (H+1)*S.m e d x := by
  have hv := (abs_le.mp (h.error x hx)).1
  unfold drift at hv
  linarith [(h.bounded _ hx).1]

theorem arc : Arc (lifted H (S.m e d)) S.left (S.D.X t) := by
  refine ⟨h.span.le,fun _ hx => (lift_cont H (h.diff hx).continuousAt).continuousWithinAt,?_⟩
  intro x hx
  have hi := Ioo_subset_Icc_self hx
  have hh := lift_deriv H (h.diff hi)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  exact mul_pos (mult_pos _ _) ((div_pos (h.force hi) h.eps).trans (h.rise hi))

theorem rapid : Rapid (lifted H (S.m e d)) (lifted H (G.branch S)) S.left (S.D.X t)
    e (S.D.c/2 / multiplier H (S.D.X T)^S.D.p) (multiplier H (S.D.X T)*r) (S.D.p+1) := by
  have hm := mult_mono h.channel.pos
  have hB := mult_pos H (S.D.X T)
  have hc := half_pos h.channel.strip.shape.pos
  refine ⟨h.eps,h.arc,?_,?_,?_⟩
  · intro x hx
    exact ⟨(mul_pos (mult_pos _ _) (h.bounded _ hx).1).le,
      mul_le_mul (hm (h.within hx).2) (h.bounded _ hx).2.le (h.bounded _ hx).1.le hB.le⟩
  · intro x hx
    exact mul_le_mul_of_nonneg_left (h.barrier hx).le (mult_pos _ _).le
  intro x hx
  have hi := Ioo_subset_Icc_self hx
  have hp := mult_pos H x
  have hv := h.rise hi
  have hu := (h.channel.column (h.within hi)).power (h.bounded _ hi).2.le (h.barrier hi)
  have hh : S.D.c/2 / multiplier H (S.D.X T)^S.D.p * multiplier H x ^ S.D.p ≤ S.D.c/2 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (hm (h.within hi).2) S.D.p) (by positivity)).trans_eq ?_
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [(lift_deriv H (h.diff hi)).deriv,mul_left_comm e]
  have hz := mul_le_mul_of_nonneg_left hv.le h.eps.le
  rw [mul_div_cancel₀ _ h.eps.ne'] at hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu.trans hz) hp.le)
  have hg := sub_pos.mpr (h.barrier hi)
  rw [lifted,lifted,← mul_sub,mul_pow,pow_succ (multiplier H x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (pow_nonneg hg.le (S.D.p+1))) hp.le)
  exact le_of_eq (by ring)

end Traverse
end Graph
end ReturnLaws
