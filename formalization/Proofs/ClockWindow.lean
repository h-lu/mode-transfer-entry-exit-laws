module

public import Statement
public import Proofs.ClockUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A uniform split into the incoming and active time intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

def duration (S : Shot s) (e d t : ℝ) := S.length e d + max t 0
def cutPoint (S : Shot s) (e d B : ℝ) := S.D.X (-(B*S.length e d))

theorem ratio_upper (hp : 0 < p) (hM : 0 < M) (hm : 0 < x) (hb : 1 ≤ b)
    (hh : 1/b ≤ (M/x)^p) : x ≤ b*M := by
  have hpos := zero_lt_one.trans_le hb
  have hw : (1/b)^p ≤ (M/x)^p :=
    (pow_le_of_le_one (by positivity) (one_div_le_one_div_of_le one_pos hb |>.trans
      (by simp)) hp.ne').trans hh
  have hv := le_of_pow_le_pow_left₀ hp.ne' (div_pos hM hm).le hw
  rw [div_le_div_iff₀ hpos hm,one_mul,mul_comm] at hv
  exact hv

theorem length_le_duration (S : Shot s) (e d t : ℝ) : S.length e d ≤ S.duration e d t :=
  le_add_of_nonneg_right (le_max_right _ _)

namespace Timing
variable (h : S.Timing T e d C ξ K L B A)
include h

theorem stage : S.Stage := h.sample.stage
theorem eps : 0 < e := h.sample.eps
theorem height : 0 < d := h.sample.height
theorem feed : 0 < S.D.c := h.sample.feedback
theorem duration_pos (t : ℝ) : 0 < S.duration e d t := h.scale.pos.trans_le (S.length_le_duration e d t)
theorem eps_le (t : ℝ) : e ≤ S.duration e d t^S.D.n :=
  h.scale.lower.trans (pow_le_pow_left₀ h.scale.pos.le (S.length_le_duration e d _) _)
theorem log_le (t : ℝ) : e*|Real.log d| ≤ S.duration e d t^S.D.n := by
  have hi := pow_le_pow_left₀ h.scale.pos.le (S.length_le_duration e d t) S.D.n
  rw [h.scale.eq] at hi
  exact (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (zero_le_one.trans h.scale.log)) h.eps.le).trans hi

theorem cut_mem : -(B*S.length e d) ∈ Icc (-S.T₁) S.T₁ :=
  ⟨neg_le_neg h.toBand.within.le,(neg_nonpos.mpr h.toBand.width.le).trans h.stage.length.le⟩

theorem split (ht : S.Hit e d t) :
    S.cutPoint e d B ∈ Icc S.left (S.D.X t) :=
  ⟨(h.stage.span h.cut_mem).1,(h.stage.mono h.cut_mem
    (Ioc_subset_Icc_self ht.1) (h.toPrepared.early ht)).le⟩

theorem time_le (ht : S.Hit e d t) : |t| ≤ B*S.duration e d t := by
  have hp := h.cut.pos
  apply abs_le.mpr
  refine ⟨(neg_le_neg (mul_le_mul_of_nonneg_left (S.length_le_duration e d t) hp.le)).trans
    (h.toPrepared.early ht).le,?_⟩
  exact (le_max_left t 0).trans ((le_add_of_nonneg_left h.scale.pos.le).trans
    (le_mul_of_one_le_left (h.duration_pos t).le h.cut.large))

theorem span (ht : S.Hit e d t) :
    S.D.X t - S.cutPoint e d B ≤ (2*K*B)*S.duration e d t := by
  have hh := h.chart.base _ h.cut_mem
  rw [abs_neg,abs_of_pos h.toBand.width] at hh
  have hk := h.toComparison.K_pos
  have ha := (h.chart.base _ (Ioc_subset_Icc_self ht.1)).trans
    (mul_le_mul_of_nonneg_left (h.time_le ht) hk.le)
  have hb := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (S.length_le_duration e d t) h.cut.pos.le) hk.le)
  unfold cutPoint
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem early_stock (ht : S.Hit e d t) (hu : u ∈ Icc (-S.T₁) (-(B*S.length e d))) :
    1/2 ≤ S.stock e d u := by
  have hm := (h.sample.mono.monotone hu.2).trans
    (h.scale.mass_edge h.height h.feed h.cut)
  have hh := h.toBand.initial_error (.inl ht)
    ⟨hu.1,hu.2.trans (h.toPrepared.early ht).le⟩ hu.2
  linarith only [(abs_le.mp hh).1,hm,h.close]

theorem early_M (hu : u ∈ Icc (-S.T₁) (-(B*S.length e d))) :
    S.M e d (S.D.X u) ≤ S.δ*A*e^2 := by
  have hi : u ∈ Icc (-S.T₁) S.T₁ := ⟨hu.1,hu.2.trans h.cut_mem.2⟩
  have hh := h.scale.quadratic h.height h.cut (le_neg.mpr hu.2)
  rw [show -|S.D.α| * (-u)^S.D.n = S.D.α * u^S.D.n by
    rw [← h.stage.neg_sign,mul_comm _ S.D.α,mul_assoc,← mul_pow,neg_one_mul,neg_neg]] at hh
  rw [(h.sample.ray.size hi h.height).2,mul_right_comm S.δ, mul_assoc _ d]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.modulation _ hi).2.1 h.stage.pos.le) hh
    (mul_pos h.height (Real.exp_pos _)).le (mul_pos h.stage.pos h.pos).le


theorem early_column (ht : S.Hit e d t) (hx : x ∈ Icc S.left (S.cutPoint e d B)) :
    ‖S.y e d x‖ ≤ (4*S.δ*A)*e^2 := by
  have hi := Icc_subset_Icc_right (h.stage.span h.cut_mem).2 hx
  obtain ⟨u,hu,rfl⟩ := h.stage.cover hi
  have hv : u ∈ Icc (-S.T₁) (-(B*S.length e d)) :=
    ⟨hu.1,(h.stage.mono.le_iff_le hu h.cut_mem).mp hx.2⟩
  have hd := h.sample.density _ (.inl ht) _ (Icc_subset_Icc_right (h.split ht).2 hx)
  have hm := ratio_upper h.stage.p_pos hd.size hd.amplitude.1 (by norm_num : (1:ℝ) ≤ 2)
    (h.early_stock ht hv)
  linarith only [hd.column,hm,h.early_M hv]

theorem before (ht : S.Hit e d t) (hx : x ∈ Icc S.start (S.cutPoint e d B)) :
    ‖S.y e d x‖ ≤ max 1 (4*S.δ*A)*e^2 := by
  rcases le_total x S.left with he|he
  · exact (h.incoming _ ⟨hx.1,he⟩).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  exact (h.early_column ht ⟨he,hx.2⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem scale_le (t : ℝ) : e ≤ S.duration e d t ^ (1+S.power) := by
  have hn : 1+S.power ≤ (S.D.n:ℝ) := by
    have hp : (1:ℝ) ≤ S.D.p := by exact_mod_cast h.stage.p_pos
    have hv : (1:ℝ) ≤ S.D.n := by exact_mod_cast h.stage.n_pos
    unfold power
    exact (add_le_add_right (div_le_self (sub_nonneg.mpr hv) hp) _).trans_eq (by ring)
  apply h.scale.lower.trans
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_ge h.scale.pos h.scale.small hn).trans
    (Real.rpow_le_rpow h.scale.pos.le (S.length_le_duration e d t)
      (add_pos one_pos h.stage.power_pos).le)

end Timing
end Shot
end ReturnLaws
