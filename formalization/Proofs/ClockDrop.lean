module

public import Statement
public import Proofs.ClockTruncated

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A decreasing primitive controlling the entire remaining amplitude gap -/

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
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem primitive_deriv (hp : 1 < p) (hg : HasDerivAt g z x) (hx : 0 < g x) (e : ℝ) :
    HasDerivAt (fun u => e / g u^(p-1))
      (-(↑(p-1):ℝ) * (e*z/g x^p)) x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  have heq : p = k+2 := by omega
  rw [heq,show k+2-1=k+1 by omega]
  apply ((hasDerivAt_const x e).div (hg.pow (k+1)) (pow_pos hx _).ne').congr_deriv
  simp only [Pi.pow_apply,zero_mul,zero_sub,Nat.add_sub_cancel,pow_succ]
  field_simp

def gapRate (S : Shot s) (H T : ℝ) :=
  multiplier H S.left * (S.D.c/2) / multiplier H (S.D.X T)^S.D.p

theorem Channel.gap_pos (h : G.Channel S r T H) : 0 < gapRate S H T :=
  div_pos (mul_pos (mult_pos _ _) (half_pos h.strip.shape.pos)) (pow_pos (mult_pos _ _) _)

namespace Traverse
variable (h : G.Traverse S r T H e d t)
include h

theorem lift_speed (hx : x ∈ Icc S.left (S.D.X t)) :
    gapRate S H T * (S.m e d x - G.branch S x) ≤
      e * (multiplier H x * (deriv (S.m e d) x + (H+1)*S.m e d x)) /
        (lifted H (S.m e d) x)^S.D.p := by
  have ha := h.barrier hx
  have hp := h.channel.column (h.within hx)
  have hm := h.bounded _ hx
  have hf := hp.force (Ioo_subset_Icc_self hm) zero_lt_one (by simpa using ha.le) le_rfl
  rw [max_eq_right ha.le,one_mul,abs_of_pos (h.force hx),abs_of_pos (sub_pos.mpr ha)] at hf
  have hv := hf.trans ((div_le_iff₀' h.eps).mp (h.rise hx).le)
  have hh := mult_mono h.channel.pos
  have h₁ := hh hx.1
  have h₂ := hh (h.within hx).2
  have hc := half_pos hp.pos
  have h₃ := sub_pos.mpr ha
  have h₄ := hm.1
  have h₅ := mult_pos H S.left
  have h₆ := mult_pos H x
  have h₇ := mult_pos H (S.D.X T)
  rw [lifted,le_div_iff₀ (pow_pos (mul_pos h₆ h₄) _),mul_pow]
  apply le_trans (b := multiplier H S.left*(S.D.c/2*(S.m e d x^S.D.p*
    (S.m e d x-G.branch S x)))) _ ((mul_le_mul h₁ hv (by positivity) h₆.le).trans_eq (by ring))
  unfold gapRate
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos h₇ _)]
  exact (show _ ≤ _ from calc
    _ ≤ multiplier H S.left*(S.D.c/2)*(S.m e d x-G.branch S x)*
        (multiplier H (S.D.X T)^S.D.p*S.m e d x^S.D.p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h₆.le h₂ _) (by positivity)) (by positivity)
    _ = _ := by ring)


theorem lifted_positive (hx : x ∈ Icc S.left (S.D.X t)) : 0 < lifted H (S.m e d) x :=
  mul_pos (mult_pos _ _) (h.bounded x hx).1

theorem gap_integral (hp : 1 < S.D.p) (ha : a ∈ Icc S.left (S.D.X t)) :
    gapRate S H T * (∫ x in a..S.D.X t, (S.m e d x - G.branch S x)) ≤
      e / lifted H (S.m e d) a^(S.D.p-1) := by
  have hi : Icc a (S.D.X t) ⊆ Icc S.left (S.D.X t) := Icc_subset_Icc_left ha.1
  have hc : ContinuousOn (fun x => S.m e d x - G.branch S x) (Icc a (S.D.X t)) :=
    fun x hx => ((h.diff (hi hx)).continuousAt.sub
      (h.channel.continuous _ (h.within (hi hx)))).continuousWithinAt
  have hb := h.lifted_positive (right_mem_Icc.mpr h.span.le)
  refine le_trans (b := e / lifted H (S.m e d) a^(S.D.p-1) -
    e / lifted H (S.m e d) (S.D.X t)^(S.D.p-1)) ?_
    (sub_le_self _ (div_nonneg h.eps.le (pow_pos hb _).le))
  apply integral_by_primitive (g := fun x => e / lifted H (S.m e d) x^(S.D.p-1)) ha.2 hc
  intro x hx
  have hd := primitive_deriv hp (lift_deriv H (h.diff (hi hx))) (h.lifted_positive (hi hx)) e
  refine ⟨_,hd,?_⟩
  rw [neg_mul,neg_add_eq_sub,sub_nonpos]
  have hh := h.lift_speed (hi hx)
  apply hh.trans
  exact le_mul_of_one_le_left ((mul_pos h.channel.gap_pos
    (sub_pos.mpr (h.barrier (hi hx)))).le.trans hh)
    (by exact_mod_cast (show 1 ≤ S.D.p-1 by omega))

end Traverse
end Graph
end ReturnLaws
