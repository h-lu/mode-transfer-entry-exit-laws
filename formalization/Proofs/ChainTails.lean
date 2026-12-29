module

public import Statement
public import Proofs.ChainProfile

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An integrable leading tail and its logarithmic correction -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}

theorem major_small (hm : 0 < M) (hd : 0 < δ) :
    ∀ᶠ w in atTop, 1 ≤ w ∧ ∀ r : ℝ, r ≤ 1 → M * major r w < δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (M*2/δ)] with w hw hδ'
  have h := zero_lt_one.trans_le hw
  have hδ : M*(2/w) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ h]
    exact (div_lt_iff₀' hd).mp hδ'
  refine ⟨hw,fun r hr => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hm.le) hδ⟩
  unfold major
  have h₁ := one_div_le_one_div_of_le h (le_self_pow₀ hw (by decide : (3:ℕ) ≠ 0))
  have h₂ := (div_le_div_of_nonneg_right hr (sq_nonneg w)).trans
    (one_div_le_one_div_of_le h (le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0)))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem Short.width_mem (hs : G.Short k a b) (hr : 0 ≤ r)
    (hx : G.c+r^m*t ∈ Icc a b) : r^m * |t| ∈ Icc 0 (b-a) := by
  refine ⟨by positivity,?_⟩
  rw [← abs_of_nonneg (pow_nonneg hr m),← abs_mul,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hs.center.1,hs.center.2]

theorem Powers.tail (hp : G.Powers k m J a b) :
    ∃ C > 0, ∀ᶠ R in atTop, 1 ≤ R ∧ ∀ r ∈ Icc (0:ℝ) 1, ∀ t, R ≤ |t| →
      G.c+r^m*t ∈ Icc a b → |G.gainRate k m J r t| ≤ C/|t|^2 + C*r/|t| := by
  obtain ⟨δ,hd,γ,_,C,hC,ht⟩ := hp.short.tubes
  obtain ⟨M,hm,he⟩ := hp.short.tilted_error hp.slow J (le_max_left 1 (b-a))
  have hc := zero_lt_one.trans_le hC
  obtain ⟨R₀,hw⟩ := eventually_atTop.1 (major_small hm hd)
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  refine ⟨(hw _ hR).1,?_⟩
  intro r hr t hRt hx
  obtain ⟨h₁,h₂⟩ := hw _ (hR.trans hRt)
  have hw' := zero_lt_one.trans_le h₁
  have hne := abs_pos.mp hw'
  have hh := hp.short.width_mem hr.1 hx
  have hu := he r hr t h₁ (hh.2.trans (le_max_right _ _)) hx
  have hb := (ht _ (side_mem hne)).absc _ (G.limit_mem hh hx _) _
    (mem_ball_iff_norm.mpr (hu.trans_lt (h₂ _ hr.2))) _ (mem_ball_self hd)
  rw [gain_scaled (hp.short.shape hx) hne,abs_div,abs_abs] at hb
  refine ((div_le_iff₀ hw').mp (hb.trans (mul_le_mul_of_nonneg_left hu hc.le))).trans_eq ?_
  unfold major
  field_simp

theorem Powers.tail_both (hp : G.Powers k m J a b) :
    ∃ C > 0, ∀ᶠ R in atTop, 1 ≤ R ∧
      (∀ t, R ≤ |t| → |G.gainRate k m J 0 t| ≤ C/|t|^2) ∧
      ∀ r ∈ Ioc (0:ℝ) 1, ∀ t, R ≤ |t| → G.c+r^m*t ∈ Icc a b →
        |G.gainRate k m J r t| ≤ C/|t|^2 + C*r/|t| := by
  obtain ⟨C,hC,hr⟩ := hp.tail
  refine ⟨C,hC,?_⟩
  filter_upwards [hr] with R hR
  refine ⟨hR.1,?_,fun r hr => hR.2 _ (Ioc_subset_Icc_self hr)⟩
  intro t ht
  have hx : G.c + (0:ℝ)^m*t ∈ Icc a b := by
    rw [zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul,add_zero]
    exact Ioo_subset_Icc_self hp.short.center
  simpa only [mul_zero,zero_div,add_zero] using hR.2 0 ⟨le_rfl,zero_le_one⟩ t ht hx

theorem Powers.integrable (hp : G.Powers k m J a b) : Integrable (G.gainRate k m J 0) := by
  obtain ⟨C,hC,hr⟩ := hp.tail_both
  obtain ⟨R,hR,ht,_⟩ := hr.exists
  exact (Action.global_bound hp.origin_cont hR hC.le ht).1

end Graded
end ReturnLaws
