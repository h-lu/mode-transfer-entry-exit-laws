module

public import Statement
public import Proofs.ShotRegion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The bootstrap region and the two logarithmic slopes -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback

def thickness (K L H : ℝ) (p : ℕ) := response L H (forcing K p)

theorem thickness_pos (hk : 0 < K) (hl : 0 < L) (hh : 0 ≤ H) (p : ℕ) :
    0 < thickness K L H p := response_pos hl hh (forcing_pos hk p)

structure Narrow (p : ℕ) (δ r K L H : ℝ) : Prop where
  pos : 0 < δ
  large : 1 ≤ K
  metric : 0 < L
  initial : 0 ≤ H
  ball : 2*(K*δ) ≤ r
  small : K*δ ≤ 1
  force : forcing K p * (K*δ)^p ≤ budget L p/2
  thin : thickness K L H p * (K*δ)^p ≤ 1/2

theorem narrow {p : ℕ} (hp : 1 ≤ p) (hr : 0 < r) (hk : 1 ≤ K)
    (hl : 0 < L) (hh : 0 ≤ H) : Small fun δ => Narrow p δ r K L H := by
  have h₀ : Tendsto (fun δ => K*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ScaleLimit.id_zero.const_mul K
  have hp' : Tendsto (fun δ => (K*δ)^p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by omega : p ≠ 0)] using h₀.pow p
  have aux (A : ℝ) : Tendsto (fun δ => A*(K*δ)^p) (𝓝[>] 0) (𝓝 0) := by
    simpa using hp'.const_mul A
  filter_upwards [ScaleLimit.pos,h₀.eventually (gt_mem_nhds (half_pos hr)),
    h₀.eventually (gt_mem_nhds zero_lt_one),
    (aux (forcing K p)).eventually (gt_mem_nhds (half_pos (budget_pos hl p))),
    (aux (thickness K L H p)).eventually (gt_mem_nhds (half_pos zero_lt_one))]
    with δ hδ h₁ h₂ h₃ h₄
  exact ⟨hδ,hk,hl,hh,by linarith,h₂.le,h₃.le,h₄.le⟩

theorem Narrow.size {p : ℕ} (h : Narrow p δ r K L H) : δ ≤ r := by
  have := mul_le_mul_of_nonneg_right h.large h.pos.le
  linarith [h.pos,h.ball]

theorem Narrow.loss {p : ℕ} (h : Narrow p δ r K L H)
    (hm : 0 ≤ M) (hb : M ≤ K*δ) :
    forcing K p * M^p ≤ budget L p/2 := by
  have hk := zero_lt_one.trans_le h.large
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hb _) (forcing_pos hk p).le).trans h.force

structure Loose (S : Shot s) (e d x : ℝ) : Prop where
  col : ‖S.z e d x‖ ≤ S.m e d x
  vari : ‖S.z₁ e d x‖ ≤ S.j e d x

structure Sharp (S : Shot s) (e d x C : ℝ) : Prop where
  m : 0 < S.m e d x
  j : 0 < S.j e d x
  col : ‖S.z e d x‖ ≤ C * S.m e d x^(S.D.p+1)
  vari : ‖S.z₁ e d x‖ ≤ C * (S.m e d x^S.D.p * S.j e d x)

structure Station (S : Shot s) (e d x r K L : ℝ) : Prop where
  box : S.D.Box e x r K L
  axes : S.Axes e d x
  bound : ‖S.y e d x‖ ≤ S.δ

theorem Station.ceiling (h : S.Station e d x r K L) : S.m e d x ≤ K*S.δ :=
  (le_abs_self _).trans ((h.box.test _).trans
    (mul_le_mul_of_nonneg_left h.bound h.box.pos.le))

namespace Loose
variable (h : S.Loose e d x)
include h

theorem m : 0 ≤ S.m e d x := (norm_nonneg _).trans h.col
theorem j : 0 ≤ S.j e d x := (norm_nonneg _).trans h.vari

theorem size (hl : S.D.P.Line e x) : ‖S.y e d x‖ ≤ 2*S.m e d x := by
  conv_lhs => rw [S.decomp]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.m,hl.norm,mul_one,two_mul]
  exact add_le_add le_rfl h.col

theorem tangent (hl : S.D.P.Line e x) : ‖S.variation e d x‖ ≤ 2*S.j e d x := by
  conv_lhs => rw [S.var_decomp]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.j,hl.norm,mul_one,two_mul]
  exact add_le_add le_rfl h.vari


variable (hs : S.Station e d x r K L) (hn : Narrow S.D.p S.δ r K L H)
include hs hn

theorem source : (1+K)*‖S.source e d x‖ ≤ forcing K S.D.p * S.m e d x^(S.D.p+1) :=
  hs.box.force (h.size hs.box.line) (hs.bound.trans hn.size)

theorem tangentSource : (1+K)*‖S.tangentSource e d x‖ ≤
    forcing K S.D.p * (S.m e d x^S.D.p * S.j e d x) :=
  hs.box.force₁ h.m (h.size hs.box.line) (hs.bound.trans hn.size) (h.tangent hs.box.line)

theorem proj : ‖S.D.P.proj e x (S.source e d x)‖ ≤
    forcing K S.D.p * S.m e d x^(S.D.p+1) := (hs.box.proj _).trans (h.source hs hn)

theorem proj₁ : ‖S.D.P.proj e x (S.tangentSource e d x)‖ ≤
    forcing K S.D.p * (S.m e d x^S.D.p * S.j e d x) :=
  (hs.box.proj _).trans (h.tangentSource hs hn)

theorem slope {w : ℝ → ℝ} {v : Vec s}
    (hw : 0 ≤ w x) (hv : (1+K)*‖v‖ ≤ forcing K S.D.p * (S.m e d x^S.D.p * w x))
    (hd : HasDerivAt w ((1/e) * (S.D.P.linearRate e x * w x + S.D.P.dual e x v)) x) :
    LowerSlope w x e (budget L S.D.p) := by
  have h₁ := (hs.box.test v).trans ((mul_le_mul_of_nonneg_right
    (show K ≤ 1+K by linarith) (norm_nonneg _)).trans hv)
  rw [← mul_assoc] at h₁
  have h₂ := (abs_le.mp (h₁.trans (mul_le_mul_of_nonneg_right
    (hn.loss h.m hs.ceiling) hw))).1
  refine ⟨hw,_,hd,?_⟩
  rw [← mul_assoc,mul_one_div_cancel hs.box.line.pos.ne',one_mul]
  linarith only [h₂,mul_le_mul_of_nonneg_right (abs_le.mp hs.box.rate).1 hw]

theorem m_slow : LowerSlope (S.m e d) x e (budget L S.D.p) :=
  h.slope hs hn h.m (by rw [← pow_succ]; exact h.source hs hn) hs.axes.m_deriv

theorem j_slow : LowerSlope (S.j e d) x e (budget L S.D.p) :=
  h.slope hs hn h.j (h.tangentSource hs hn) hs.axes.j_deriv

end Loose

end Shot
end ReturnLaws
