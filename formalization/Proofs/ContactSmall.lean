module

public import Statement
public import Proofs.ContactZeta

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## All roots for small height and the limiting even-order maximum -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem LogData.log_scale (h : P.LogData n T e M) (hz : zeta n e*z ∈ Icc (-T) T) :
    |P.logR n e (zeta n e*z)/zeta n e| ≤ M*|z| := by
  have hw := zeta_pos n h.small
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
  apply (h.log_linear hz).trans_eq
  rw [abs_mul,abs_of_pos hw]
  ring

theorem LogData.f_scale (h : P.LogData n T e M) (δ z : ℝ) :
    P.f n δ e (zeta n e*z)/(e*zeta n e) =
      -P.level n e (zeta n e*z)/zeta n e + P.H δ e/zeta n e := by
  have he := h.small
  rw [P.f_level n δ he,mul_div_mul_left _ _ he.ne',← add_div]
  congr 1
  ring

theorem Regular.small_loc (h : P.Regular n) (hg : P.LogData n T e M)
    (hK : 0 ≤ K) (hh : |P.H δ e| ≤ K*zeta n e) (ht : P.Zero n δ T e t) :
    |t| ≤ max 1 ((K+M)/|P.α n|) * zeta n e := by
  have hw := zeta_pos n hg.small
  let z := t/zeta n e
  have hz : zeta n e * z = t := mul_div_cancel₀ _ hw.ne'
  have hv := hg.f_scale δ z
  rw [hg.level_scale,hz,ht.2,zero_div] at hv
  have hu : |P.α n| * |z|^n ≤ K + M*|z| := by
    have h₀ : P.α n*z^n = -(P.H δ e/zeta n e + P.logR n e t/zeta n e) := by
      linarith only [hv]
    rw [← abs_pow,← abs_mul,h₀,abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    have h₁ := hg.log_scale (show zeta n e*z ∈ Icc (-T) T by rw [hz]; exact ht.1)
    rwa [hz] at h₁
  have hb := order_bound h.order (abs_pos.mpr h.leading) hK hu
  unfold z at hb
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw] at hb
  exact hb

theorem Regular.small_law (h : P.Regular n) (hc : P.Controlled) (δ : ℝ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) (hK : 0 < K) (L : ℝ) :
    ∃ C > 0, Small fun e =>
      |P.H δ e| ≤ K*zeta n e → P.SmallLaw n δ T e L C := by
  obtain ⟨M,_,hg⟩ := h.log_data hc hT ht
  let B := max 1 ((K+M)/|P.α n|)
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max B (M*L^2 + M*L),hb.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hg,zeta_control h.order hT L] with e he hr
  intro hh
  have hw := zeta_pos n he.small
  refine ⟨hr.2,fun t ht => (h.small_loc he hK.le hh ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le),?_⟩
  intro z hz
  rw [he.f_scale,add_sub_right_comm,add_sub_cancel_right]
  exact (he.critical_error hr.1 hr.2 hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)


def layer (P : Contact d) (n : ℕ) (M : ℝ) := max 1 (M/|P.α n|)

theorem layer_pos (P : Contact d) (n : ℕ) (M : ℝ) : 0 < P.layer n M :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem Regular.even_loc (h : P.Regular n) (hn : Even n)
    (h₀ : 0 ≤ P.α n*z^n + x) (hx : |x| ≤ M*|z|) : |z| ≤ P.layer n M := by
  unfold layer
  rw [← zero_add M]
  apply order_bound h.order (abs_pos.mpr h.leading) le_rfl
  rw [abs_of_neg (h.negative hn),hn.pow_abs]
  linarith only [h₀,(le_abs_self x).trans hx]

theorem Regular.crit_max (h : P.Regular n) (hn : Even n) :
    ∃ z ∈ Icc (-(P.layer n |P.transport P.b|)) (P.layer n |P.transport P.b|),
      IsGreatest (range (P.critical n)) (P.critical n z) := by
  let L := P.layer n |P.transport P.b|
  have hl := P.layer_pos n |P.transport P.b|
  have h₀ : (0:ℝ) ∈ Icc (-L) L := ⟨neg_nonpos.mpr hl.le,hl.le⟩
  have hc : ContinuousOn (P.critical n) (Icc (-L) L) := by unfold critical; fun_prop
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc
  refine ⟨z,hz,mem_range_self _,?_⟩
  rintro _ ⟨y,rfl⟩
  rcases le_total 0 (P.critical n y) with hy|hy
  · exact hm (abs_le.mp (h.even_loc hn hy (abs_mul _ _).le))
  have he : P.critical n 0 = 0 := by
    have hne : n ≠ 0 := by have := h.order; omega
    simp [critical,zero_pow hne]
  exact hy.trans (he.symm.trans_le (hm h₀))

theorem Regular.scaled_min (h : P.Regular n) (hn : Even n) (hg : P.LogData n T e M) :
    ∃ z ∈ Icc (-(P.layer n M)) (P.layer n M),
      P.level n e (zeta n e*z) = P.threshold n T e := by
  obtain ⟨t,ht,ht',h₀,_⟩ := hg.min_level
  have hw := zeta_pos n hg.small
  let z := t/zeta n e
  have hz : zeta n e*z = t := mul_div_cancel₀ _ hw.ne'
  have h₁ := hg.log_scale (show zeta n e*z ∈ Icc (-T) T by rw [hz]; exact ht)
  refine ⟨z,abs_le.mp (h.even_loc hn ?_ h₁),by rwa [hz]⟩
  rw [← hg.level_scale,hz,ht']
  exact div_nonneg (neg_nonneg.mpr h₀) hw.le

end Contact
end ReturnLaws

