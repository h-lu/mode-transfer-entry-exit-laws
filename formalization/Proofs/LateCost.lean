module

public import Statement
public import Proofs.LateSeparation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The logarithmic cost away from the truncated endpoint -/

theorem Comparable.logs {a b C : ℝ} (h : Comparable C a b) (hc : 0 < C) :
    |Real.log a - Real.log b| ≤ Real.log C := by
  have hp := pos_of_mul_pos_right (h.1.trans_le h.2.1) hc.le
  have h₁ := Real.log_le_log h.1 h.2.1
  have h₂ := Real.log_le_log hp h.2.2
  rw [Real.log_mul hc.ne' hp.ne'] at h₁
  rw [Real.log_mul hc.ne' h.1.ne'] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option synthInstance.maxHeartbeats 180000
namespace Shot
variable {s : ℕ} {S : Shot s} {t u T e d a b x C K L r tol η : ℝ}
    {ω₀ : ℝ → ℝ}

theorem Stage.w_tendsto (h : S.Stage) : Tendsto S.w (𝓝[>] 0) (𝓝 0) := by
  have hp := one_div_pos.mpr h.n_cast
  have hh := (Real.continuous_rpow_const hp.le).tendsto 0
  rw [Real.zero_rpow hp.ne'] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem Stage.ew_zero (h : S.Stage) : Tendsto (fun e => e/S.w e) (𝓝[>] 0) (𝓝 0) := by
  have hn : S.D.n-1 ≠ 0 := by have := h.regular.order; omega
  have hh := h.w_tendsto.pow (S.D.n-1)
  rw [zero_pow hn] at hh
  apply hh.congr'
  filter_upwards [ScaleLimit.pos] with e he
  rw [eq_div_iff (S.w_pos he).ne',← pow_succ,h.succ,h.w_pow he]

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

theorem distance_free (G : Graph s) (S : Shot s) (he : 0 < e) (ht : 0 ≤ t) (hw : t+S.w e ≤ T) :
    G.distanceScale S T e t = Real.exp (-G.I S t/e) / (1+t/S.w e)^(S.D.n-1) := by
  have h₀ := S.w_pos he
  rw [distanceScale,Shot.width_eq,min_eq_left
    ((naturalWidth_le he ht).trans (by linarith : S.w e ≤ T-t)),naturalWidth]
  field_simp

theorem distance_log (G : Graph s) (S : Shot s) (he : 0 < e) (ht : 0 ≤ t)
    (hw : t+S.w e ≤ T) :
    Real.log (G.distanceScale S T e t) =
      -(G.I S t/e) - ((S.D.n-1:ℕ):ℝ) * Real.log (1+t/S.w e) := by
  have h₀ := S.w_pos he
  rw [distance_free G S he ht hw,Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,Real.log_pow,neg_div]

theorem Coarse.log_error (h : G.Coarse S T e K) (hK : 0 < K) (ht : t ∈ Ico (0:ℝ) T)
    (hw : t+S.w e ≤ T) :
    |logScale (S.delta T e t) - G.I S t/e| ≤
      Real.log K + ((S.D.n-1:ℕ):ℝ) * (t/S.w e) := by
  have hh := (h.2 t ht).logs hK
  rw [distance_log G S h.1.pos ht.1 hw] at hh
  have hp := div_nonneg ht.1 (S.w_pos h.1.pos).le
  have hv := Real.log_nonneg (le_add_of_nonneg_right hp)
  have hu := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hp)
  rw [add_sub_cancel_left] at hu
  have hm := Nat.cast_nonneg (α := ℝ) (S.D.n-1)
  have hl := mul_nonneg hm hv
  have hb := mul_le_mul_of_nonneg_left hu hm
  rw [logScale_eq]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).2],by linarith [(abs_le.mp hh).1]⟩

structure Asymptotic (G : Graph s) (S : Shot s) (T C K : ℝ) : Prop where
  action : G.Action S T C
  pos : 0 < K
  bound : Small fun e => G.Coarse S T e K

namespace Asymptotic
variable (h : G.Asymptotic S T C K)
include h

theorem fixed (ht : t ∈ Ico (0:ℝ) T) :
    Tendsto (fun e => -e*Real.log (S.delta T e t)) (𝓝[>] 0) (𝓝 (G.I S t)) := by
  have ht' := h.action.stage.w_tendsto.eventually (gt_mem_nhds (sub_pos.mpr ht.2))
  have hh := (ScaleLimit.id_zero.mul_const (Real.log K)).add
    (h.action.stage.ew_zero.mul_const (((S.D.n-1:ℕ):ℝ)*t))
  rw [zero_mul,zero_mul,add_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [h.bound,ht'] with e he hw
  have hu := mul_le_mul_of_nonneg_left (he.log_error h.pos ht (by linarith)) he.1.pos.le
  rw [← abs_of_pos he.1.pos,← abs_mul,abs_of_pos he.1.pos,mul_sub,mul_div_cancel₀ _ he.1.pos.ne',
    logScale_eq,mul_neg] at hu
  rw [Real.norm_eq_abs,neg_mul]
  exact hu.trans_eq (by ring)

theorem zero_delta :
    ∃ d > 0, Small fun e => d ≤ S.delta T e 0 := by
  refine ⟨1/K,one_div_pos.mpr h.pos,?_⟩
  filter_upwards [h.bound,h.action.stage.w_tendsto.eventually (gt_mem_nhds h.action.pos)]
    with e he hw
  have hh := (he.2 _ ⟨le_rfl,h.action.pos⟩).2.1
  rw [distance_free G S he.1.pos le_rfl (by linarith),h.action.zero] at hh
  simp only [neg_zero,zero_div,Real.exp_zero,add_zero,one_pow,div_one] at hh
  rw [div_le_iff₀ h.pos,mul_comm]
  exact hh

end Asymptotic
end Graph
end ReturnLaws
