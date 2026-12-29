module

public import Statement
public import Proofs.LateAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform lower estimates for the frozen field -/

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

theorem lower_power (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b^(p-1)*(b-a) ≤ b^p - a^p := by
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (p-1)) ha
  rw [← pow_succ,Nat.sub_add_cancel hp] at hu
  rw [mul_sub,← pow_succ,Nat.sub_add_cancel hp]
  exact sub_le_sub_left hu _

namespace Positive
variable (h : G.Positive S r x)
include h

theorem sub_power :
    MonotoneOn (fun m => G.growth S x m - S.D.c/2*m^S.D.p) (Icc 0 r) := by
  have hd (m) (hm : m ∈ Icc (0:ℝ) r) :
      HasDerivAt (fun m => G.growth S x m - S.D.c/2*m^S.D.p)
        (m^(S.D.p-1)*(G.strength S x m - S.D.p*S.D.c/2)) m := by
    apply ((h.derivative hm).sub (((hasDerivAt_id' m).pow S.D.p).const_mul (S.D.c/2))).congr_deriv
    ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun m hm => by
      have hi := interior_subset hm
      rw [(hd m hi).deriv]
      exact mul_nonneg (pow_nonneg hi.1 _) (sub_nonneg.mpr (h.strength _ hi).1)

theorem growth_low (ha : a ∈ Icc (0:ℝ) r) (hb : b ∈ Icc (0:ℝ) r) (hab : a ≤ b) :
    S.D.c/2 * (b^(S.D.p-1)*(b-a)) ≤ G.growth S x b - G.growth S x a := by
  refine (mul_le_mul_of_nonneg_left (lower_power h.order ha.1 hab) (half_pos h.pos).le).trans ?_
  linarith [h.sub_power ha hb hab]

theorem growth_abs (ha : a ∈ Icc (0:ℝ) r) (hb : b ∈ Icc (0:ℝ) r) :
    S.D.c/2 * ((max a b)^(S.D.p-1)*|b-a|) ≤ |G.growth S x b - G.growth S x a| := by
  rcases le_total a b with hl|hl
  · rw [max_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr (h.mono.monotoneOn ha hb hl))]
    exact h.growth_low ha hb hl
  rw [max_eq_left hl,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (h.mono.monotoneOn hb ha hl))]
  exact h.growth_low hb ha hl

end Positive

structure Column (G : Graph s) (S : Shot s) (r x : ℝ) : Prop extends G.Positive S r x where
  mem : G.branch S x ∈ Icc 0 r
  nonneg : 0 ≤ G.growth S x (G.branch S x)
  vanishes : G.f S 0 x (G.branch S x) = 0
  eigen : G.unstable S x = (G.branch S x)^S.D.p * G.strength S x (G.branch S x)

theorem Shape.columns (h : G.Shape S r) : ∀ᶠ x in 𝓝 S.D.P.b, G.Column S r x := by
  obtain ⟨g,hg⟩ := rate_factor h.stage h.even
  filter_upwards [h.positive,h.solution,h.unstable_eq,eventually_nhdsWithin_iff.mp h.root,hg.eq,
    hg.near h.stage] with x hp hs he hr hl hn
  refine ⟨hp,hs.2,?_,hs.1,he⟩
  rcases le_or_gt x S.D.P.b with hx|hx
  · rw [growth,branch_zero G S hx,zero_pow h.stage.p_pos.ne',zero_mul,add_zero,hl]
    have ho : Odd (S.D.n-1) := by
      have := h.even
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at this
      have := h.stage.n_pos
      omega
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (ho.pow_nonpos (sub_nonpos.mpr hx)) hn.le)
  exact le_of_eq (hr hx).1.2.1.symm

namespace Column
variable (h : G.Column S r x)
include h

theorem zero (ha : 0 < G.branch S x) : G.growth S x (G.branch S x) = 0 := by
  have hh := h.vanishes
  rw [f_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha.ne'

theorem rate (ha : 0 < G.branch S x) :
    deriv (G.f S 0 x) (G.branch S x) = G.unstable S x := by
  rw [(h.toPositive.f_derivative h.mem).deriv,h.zero ha,zero_add,h.eigen]

theorem rate_pos (ha : 0 < G.branch S x) : 0 < G.unstable S x := by
  rw [h.eigen]
  exact mul_pos (pow_pos ha _) (h.strength_pos h.mem)

theorem above (hm : m ≤ r) (ha : G.branch S x < m) : 0 < G.f S 0 x m := by
  have hp := h.mem.1.trans_lt ha
  rw [f_zero]
  exact mul_pos hp (h.nonneg.trans_lt (h.mono h.mem ⟨hp.le,hm⟩ ha))

theorem below (hm : 0 < m) (ha : m < G.branch S x) : G.f S 0 x m < 0 := by
  rw [f_zero]
  exact mul_neg_of_pos_of_neg hm ((h.mono ⟨hm.le,ha.le.trans h.mem.2⟩ h.mem ha).trans_eq
    (h.zero (hm.trans ha)))

theorem ne (hm : m ∈ Ioc (0:ℝ) r) (ha : m ≠ G.branch S x) : G.f S 0 x m ≠ 0 :=
  ha.lt_or_gt.elim (fun hh => (h.below hm.1 hh).ne) (fun hh => (h.above hm.2 hh).ne')

theorem abs_low (hm : m ∈ Icc (0:ℝ) r) :
    m * (S.D.c/2) * ((max (G.branch S x) m)^(S.D.p-1) * |m-G.branch S x|) ≤
      |G.f S 0 x m| := by
  rw [f_zero,abs_mul,abs_of_nonneg hm.1,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.1
  refine (h.toPositive.growth_abs h.mem hm).trans ?_
  rcases h.mem.1.eq_or_lt with he|hp
  · have hh := h.mono.monotoneOn h.mem hm (he.symm.trans_le hm.1)
    rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (h.nonneg.trans hh)]
    exact sub_le_self _ h.nonneg
  rw [h.zero hp,sub_zero]

theorem force (hm : m ∈ Icc (0:ℝ) r) (hk : 0 < κ) (ha : κ * G.branch S x ≤ m)
    (hl : κ ≤ 1) :
    κ * (S.D.c/2) * ((max (G.branch S x) m)^S.D.p * |m-G.branch S x|) ≤
      |G.f S 0 x m| := by
  let M := max (G.branch S x) m
  have hM : 0 ≤ M := hm.1.trans (le_max_right _ _)
  have ht : κ*M ≤ m := by
    unfold M
    rw [mul_max_of_nonneg _ _ hk.le]
    exact max_le ha (mul_le_of_le_one_left hm.1 hl)
  calc
    _ = (κ*M)*(S.D.c/2)*(M^(S.D.p-1)*|m-G.branch S x|) := by
      have he : M^S.D.p = M^(S.D.p-1)*M := by rw [← pow_succ,Nat.sub_add_cancel h.order]
      change κ * (S.D.c/2) * (M^S.D.p * |m-G.branch S x|) = _
      rw [he]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (half_pos h.pos).le) (by positivity)).trans (h.abs_low hm)

end Column
end Graph
end ReturnLaws
