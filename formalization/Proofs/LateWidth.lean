module

public import Statement
public import Proofs.LatePrefactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Comparison scale for the truncated action tail -/

namespace Shot
variable {s : ℕ} {S : Shot s} {t u T e : ℝ}

def naturalWidth (S : Shot s) (e t : ℝ) :=
  S.w e / (1+t/S.w e)^(S.D.n-1)

theorem width_eq (S : Shot s) (T e t : ℝ) :
    S.width T e t = min (S.naturalWidth e t) (T-t) := rfl

theorem naturalWidth_pos (he : 0 < e) (ht : 0 ≤ t) : 0 < S.naturalWidth e t := by
  have := S.w_pos he
  unfold naturalWidth
  positivity

theorem naturalWidth_le (he : 0 < e) (ht : 0 ≤ t) : S.naturalWidth e t ≤ S.w e := by
  have hw := S.w_pos he
  apply div_le_self hw.le
  exact one_le_pow₀ (le_add_of_nonneg_right (div_nonneg ht hw.le))

theorem width_pos (he : 0 < e) (ht : t ∈ Ico (0:ℝ) T) : 0 < S.width T e t :=
  lt_min (naturalWidth_pos he ht.1) (sub_pos.mpr ht.2)

theorem width_le (S : Shot s) (T e t : ℝ) : S.width T e t ≤ S.naturalWidth e t := min_le_left _ _

theorem width_end (S : Shot s) (T e t : ℝ) : t + S.width T e t ≤ T :=
  add_le_of_le_sub_left (min_le_right _ _)

theorem Stage.width_mul (h : S.Stage) (he : 0 < e) (ht : 0 ≤ t) :
    (S.w e + t)^(S.D.n-1) * S.naturalWidth e t = e := by
  have hw := S.w_pos he
  have hh : 1 + t/S.w e = (S.w e+t)/S.w e := by field_simp
  rw [naturalWidth,hh,div_pow,div_div_eq_mul_div,← pow_succ',h.succ,h.w_pow he]
  field_simp

end Shot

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

theorem upper_power (ha : 0 ≤ a) (hb : a ≤ b) (p : ℕ) :
    b^p - a^p ≤ (p:ℝ)*b^(p-1)*(b-a) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hb)
  have hh := Finset.sum_le_card_nsmul (Finset.range p)
    (fun i => b^i*a^(p-1-i)) (b^(p-1)) fun i hi => by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb (p-1-i))
        (pow_nonneg (ha.trans hb) i)).trans_eq
      rw [← pow_add,Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
  simpa only [Finset.card_range,nsmul_eq_mul] using hh

namespace Action
variable (h : G.Action S T C)
include h

theorem local_diff (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (hu' : u ≤ t + S.naturalWidth e t) :
    G.I S u - G.I S t ≤ 2*Shot.β S.D*S.D.n*e := by
  have hβ := h.stage.β_pos
  rcases le_total u t with hle|hle
  · exact (sub_nonpos.mpr (h.mono.monotoneOn hu ht hle)).trans (by positivity)
  have hz : u ≤ S.w e+t := by linarith [naturalWidth_le (S := S) he ht.1]
  have hb := pow_le_pow_left₀ hu.1 hz (S.D.n-1)
  have hd := h.stage.width_mul he ht.1
  have hi : u^(S.D.n-1)*(u-t) ≤ e := by
    exact (mul_le_mul hb (by linarith : u-t ≤ S.naturalWidth e t) (sub_nonneg.mpr hle)
      (pow_nonneg (hu.1.trans hz) _)).trans_eq hd
  have ha := (upper_power ht.1 hle S.D.n)
  rw [mul_assoc] at ha
  exact (h.diff_bounds ht hu hle).2.trans
    ((mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)))
      (by positivity : 0 ≤ 2*Shot.β S.D)).trans_eq (mul_assoc _ _ _).symm)

theorem compare_power (he : 0 < e) (ht : 0 ≤ t) (hu : t ≤ u) :
    (S.w e+t)^(S.D.n-1)*(u-t) ≤ (2:ℝ)^(S.D.n-1)*(e + (u^S.D.n-t^S.D.n)) := by
  have hw := S.w_pos he
  have hp := h.stage.n_pos
  have hn := sub_nonneg.mpr (pow_le_pow_left₀ ht hu S.D.n)
  have hm {v : ℝ} (hv : S.w e+t ≤ 2*v) (hv' : v^(S.D.n-1)*(u-t) ≤ e + (u^S.D.n-t^S.D.n)) :
      (S.w e+t)^(S.D.n-1)*(u-t) ≤ (2:ℝ)^(S.D.n-1)*(e + (u^S.D.n-t^S.D.n)) := by
    have hh := pow_le_pow_left₀ (add_nonneg hw.le ht) hv (S.D.n-1)
    rw [mul_pow] at hh
    refine (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' (by positivity)
  rcases le_total (S.w e) u with hx|hx
  · exact hm (by linarith : S.w e+t ≤ 2*u)
      ((lower_power hp ht hu).trans (le_add_of_nonneg_left he.le))
  apply hm (by linarith : S.w e+t ≤ 2*S.w e)
  apply le_trans _ (le_add_of_nonneg_right hn)
  apply (mul_le_mul_of_nonneg_left (by linarith : u-t ≤ S.w e)
    (pow_nonneg hw.le (S.D.n-1))).trans_eq
  rw [← pow_succ,h.stage.succ,h.stage.w_pow he]

omit h in
def decay (S : Shot s) := (Shot.β S.D/2)/(2:ℝ)^(S.D.n-1)

theorem decay_pos : 0 < decay S := div_pos (half_pos h.stage.β_pos) (by positivity)

theorem linear_lower (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (hle : t ≤ u) :
    decay S * ((u-t)/S.naturalWidth e t) ≤
      Shot.β S.D/2 + (G.I S u-G.I S t)/e := by
  have hh := h.compare_power he ht.1 hle
  have hk := naturalWidth_pos (S := S) he ht.1
  have hb := h.stage.width_mul he ht.1
  have hv : (u-t)/S.naturalWidth e t ≤
      (2:ℝ)^(S.D.n-1)*(1+(u^S.D.n-t^S.D.n)/e) := by
    apply (div_le_iff₀ hk).mpr
    apply le_of_mul_le_mul_left _ (by have := S.w_pos he; have := ht.1; positivity : 0 < (S.w e+t)^(S.D.n-1))
    refine hh.trans_eq ?_
    rw [mul_left_comm (a := (S.w e+t)^(S.D.n-1)),hb]
    field_simp
  refine (mul_le_mul_of_nonneg_left hv h.decay_pos.le).trans ?_
  rw [decay,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_add,mul_one,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (h.diff_bounds ht hu hle).1 he.le)

end Action
end Graph
end ReturnLaws
