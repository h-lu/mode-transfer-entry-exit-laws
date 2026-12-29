module

public import Statement
public import Proofs.FrozenRows
public import Proofs.FrozenScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quantitative central propagation at a frozen matrix without a gap -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
variable {U : Functional n} {p : ℝ → ℝ} {y r : ℝ → Vec n}

structure Forced (A : Op n) (y r : ℝ → Vec n) (p : ℝ → ℝ) (a b η d H K X : ℝ) : Prop where
  small : 0 < η
  pos : 0 < d
  le : d ≤ 1
  hlarge : 1 ≤ H
  klarge : 1 ≤ K
  size : 0 ≤ X
  roots : ∀ z, (cp A).eval z = 0 → ‖A‖+‖z‖ ≤ K-1
  equation : ∀ t ∈ Icc a b, HasDerivWithinAt y
    ((1/η) • (A (y t) - p t • y t + r t)) (Icc a b) t
  loss : ∀ t ∈ Icc a b, absc A + H*d ≤ p t
  source : ∀ t ∈ Icc a b, ‖r t‖ ≤ H*d*X
  initial : ‖y a‖ ≤ X

namespace Forced

variable (h : Forced A y r p a b η d H K X)
include h

theorem scale : 1 ≤ K/d := (one_le_div h.pos).mpr (h.le.trans h.klarge)

theorem scalar (z : ℂ) (U : Functional n) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => U (y t))
      ((1/η) • (z * U (y t) - p t • U (y t) + (step A z U (y t) + U (r t)))) (Icc a b) t := by
  have he := U.hasFDerivAt.comp_hasDerivWithinAt t (h.equation t ht)
  rw [map_smul,map_add,map_sub,map_smul] at he
  have heq : z * U (y t) - p t • U (y t) + (step A z U (y t) + U (r t)) =
      U (A (y t)) - p t • U (y t) + U (r t) := by
    change z * U (y t) - p t • U (y t) + (U (A (y t)) - z * U (y t) + U (r t)) = _
    abel
  rw [heq]
  exact he

theorem algebra (hm : 0 < j) (hu : 0 ≤ L) :
    L*(K-1)*(K/d)^(j-1)*X + L*(H*d*X) ≤ H*d*(L*(K/d)^j*X) := by
  have hk := h.klarge
  have hd := h.pos
  have hh := h.hlarge
  have hx := h.size
  let v := (K/d)^(j-1)
  have hv : 1 ≤ v := one_le_pow₀ h.scale
  have hb : K-1 + H*d ≤ H*K := by
    nlinarith only [mul_le_mul_of_nonneg_left h.le (zero_le_one.trans hh),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk)]
  rw [show (K/d)^j = v * (K/d) by rw [← pow_succ, Nat.sub_add_cancel hm]]
  calc
    _ ≤ L*(K-1)*v*X + L*(H*d*X)*v := add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) hv)
    _ = (K-1+H*d)*(L*v*X) := by ring
    _ ≤ H*K*(L*v*X) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp


theorem along (hZ : ∀ z ∈ Z, (cp A).eval z = 0)
    (hz : annihilates A Z U) (ht : t ∈ Icc a b) :
    ‖U (y t)‖ ≤ ‖U‖ * (K/d)^(Z.card-1) * X := by
  have hd := h.pos
  have hk := h.klarge
  have hh := h.hlarge
  have hx := h.size
  induction Z using Multiset.induction_on generalizing U t with
  | empty => rw [empty hz]; simp
  | @cons z Z ih =>
    rw [Multiset.card_cons,Nat.add_sub_cancel]
    have hroot := hZ z (Multiset.mem_cons_self _ _)
    refine damped (y := fun t => U (y t)) (z := z) (p := p)
      (r := fun t => step A z U (y t) + U (r t)) (d := H*d)
      h.small (by positivity) (by positivity) (h.scalar z U)
      (fun t ht => (add_le_add_left (re_le_absc hroot) _).trans (h.loss t ht)) ?_ ?_ ht
    · intro s hs
      have hr := U.le_of_opNorm_le le_rfl (r s)
      have hs' := hr.trans (mul_le_mul_of_nonneg_left (h.source s hs) (norm_nonneg _))
      rcases eq_or_ne Z 0 with rfl|hne
      · rw [empty (strip hz),zero_apply,zero_add,Multiset.card_zero,pow_zero,mul_one]
        exact hs'.trans_eq (by ring)
      have ih' := ih (fun w hw => hZ w (Multiset.mem_cons_of_mem hw)) (strip hz) hs
      have hb := (step_norm A z U).trans (mul_le_mul_of_nonneg_left (h.roots z hroot)
        (norm_nonneg _))
      apply (norm_add_le _ _).trans
      apply le_trans (add_le_add (ih'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) hx)) hs')
      exact h.algebra (Multiset.card_pos.mpr hne) (norm_nonneg _)
    apply (U.le_opNorm _).trans
    exact mul_le_mul (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h.scale))
      h.initial (norm_nonneg _) (by positivity)

theorem all (U : Functional n) (ht : t ∈ Icc a b) :
    ‖U (y t)‖ ≤ ‖U‖ * (K/d)^(n-1) * X := by
  simpa only [cp_card] using h.along (fun z hz => (cp_root _ _).mp hz) (full A U) ht


theorem bound (ht : t ∈ Icc a b) : ‖y t‖ ≤ (K/d)^(n-1) * X := by
  have hd := h.pos
  have hk := h.klarge
  have hx := h.size
  rcases eq_or_ne ‖y t‖ 0 with he|he
  · rw [he]; positivity
  obtain ⟨g,hg,hu⟩ := exists_dual_vector ℝ (y t) he
  let U : Functional n := Complex.ofRealCLM.comp g
  have h₁ : ‖U‖ ≤ 1 := by
    apply (Complex.ofRealCLM.opNorm_comp_le g).trans
    rw [hg,Complex.ofRealCLM_norm,mul_one]
  have h₂ : ‖U (y t)‖ = ‖y t‖ := by
    change ‖(g (y t) : ℂ)‖ = _
    rw [hu]
    simp
  have h₃ := (h.all U ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) hx)
  rwa [h₂,one_mul] at h₃

end Forced
end Frozen
end ReturnLaws
