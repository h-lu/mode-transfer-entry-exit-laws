module

public import Statement
public import Proofs.ClockBranch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common sequence law for finite and infinite scaled hitting times -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}

structure Rescaled (P : Timer s) (S : Shot s) (G : Graph s) (r R Q T H : ℝ)
    (ε τ : ℕ → ℝ) (J : ℝ) : Prop where
  delay : P.Delay S G r R Q T H
  order : 1 < S.D.p
  eps : NullSeq ε
  range : ∀ᶠ i in atTop, τ i ∈ Icc 0 T
  mass : Tendsto (fun i => S.J (τ i/S.w (ε i))) atTop (𝓝 J)

namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J)
include h

theorem stage : S.Stage := h.delay.stage
theorem feed : 0 < S.D.c := h.delay.feed
theorem positive : ∀ᶠ i in atTop, 0 < ε₀ i := h.eps.eventually ScaleLimit.pos
theorem shots : ∀ᶠ i in atTop, S.Shooting T (ε₀ i) := h.eps.eventually h.delay.tracked.static.shooting
theorem hit : ∀ᶠ i in atTop, S.Hit (ε₀ i) (AtHit S ε₀ τ₀ i) (τ₀ i) := by
  filter_upwards [h.shots,h.range] with i hs ht
  exact hs.hit ht

theorem traverse : ∀ᶠ i in atTop,
    G.Traverse S r T H (ε₀ i) (AtHit S ε₀ τ₀ i) (τ₀ i) := by
  filter_upwards [h.eps.eventually h.delay.tracked.allShots.shots,h.range] with i hs ht
  exact hs _ ht

theorem timing : ∃ C ξ K L B A, ∀ᶠ i in atTop,
    S.Timing T (ε₀ i) (AtHit S ε₀ τ₀ i) C ξ K L B A := by
  obtain ⟨C,ξ,K,L,B,A,hc⟩ := h.delay.cases
  refine ⟨C,ξ,K,L,B,A,?_⟩
  filter_upwards [h.eps.eventually hc,h.range] with i hs ht
  exact hs _ ht

theorem lower : S.J 0 ≤ J := by
  apply ge_of_tendsto h.mass
  filter_upwards [h.positive,h.range] with i he hi
  exact h.stage.J_mono.monotone (div_nonneg hi.1 (S.w_pos he).le)

theorem pos : 0 < J := (h.stage.J_pos 0).trans_le h.lower

theorem before (hu : S.J u < J) :
    ∀ᶠ i in atTop, S.w (ε₀ i)*u ∈ Icc (-S.T₁) (τ₀ i) := by
  filter_upwards [h.positive,h.mass.eventually (lt_mem_nhds hu),
    h.eps.eventually (h.stage.scaled_inside u)] with i he hi hx
  exact ⟨hx.1,((lt_div_iff₀' (S.w_pos he)).mp (h.stage.J_mono.lt_iff_lt.mp hi)).le⟩

theorem error_zero :
    Tendsto (fun i => S.E (ε₀ i) (AtHit S ε₀ τ₀ i)) atTop (𝓝 0) := by
  obtain ⟨_,_,hs⟩ := h.delay.tracked.static.shots allowed
  apply h.stage.E_tendsto allowed.enlarge |>.comp
    (show Tendsto (fun i => (ε₀ i,AtHit S ε₀ τ₀ i)) atTop (heights (enlarged trivialAllowance)) from ?_)
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h.eps,tendsto_principal.mpr ?_⟩
  filter_upwards [h.eps.eventually hs,h.range] with i he ht
  exact (he.2.1.2.2 _ ht).2.1

theorem parameter : Tendsto (fun i => S.G (ε₀ i) (AtHit S ε₀ τ₀ i)) atTop (𝓝 (1/J)) := by
  have ht := (h.delay.tracked.static.mass_limit h.eps h.range).div h.mass h.pos.ne'
  apply ht.congr
  intro i
  rw [Pi.div_apply,Shot.mass,mul_div_cancel_right₀ _ (h.stage.J_pos _).ne']
  rfl

theorem height : Tendsto (fun i => S.scaledHeight (ε₀ i) (AtHit S ε₀ τ₀ i)) atTop
    (𝓝 ((1/((S.D.p:ℝ)*S.D.c*J))^(1/(S.D.p:ℝ)))) := by
  have hc := mul_pos h.stage.p_cast h.feed
  apply positive_root_limit h.stage.p_pos
  · filter_upwards [h.shots,h.range] with i hi ht
    exact (h.stage.scaled_pos hi.pos (hi.target_pos ht)).le
  have hh := h.parameter.div_const ((S.D.p:ℝ)*S.D.c)
  rw [div_div,mul_comm J] at hh
  refine hh.congr' ?_
  filter_upwards [h.positive] with i he
  rw [h.stage.G_height he,Shot.factor,scaledHeight,div_pow,div_pow,mul_pow]
  have := h.stage.p_cast
  have := h.feed
  field_simp


theorem stock (hu : S.J u < J) :
    Tendsto (fun i => S.stock (ε₀ i) (AtHit S ε₀ τ₀ i) (S.w (ε₀ i)*u))
      atTop (𝓝 (1-S.J u/J)) := by
  obtain ⟨C,_,K,L,B,_,hh⟩ := h.timing
  have ha := h.parameter.mul_const (S.J u)
  rw [one_div,inv_mul_eq_div] at ha
  have hb := h.error_zero.const_mul (S.totalError C K L B)
  rw [mul_zero] at hb
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub ha
  have hd : Tendsto (fun i => S.stock (ε₀ i) (AtHit S ε₀ τ₀ i) (S.w (ε₀ i)*u) +
      S.G (ε₀ i) (AtHit S ε₀ τ₀ i) * S.J u - 1) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
    filter_upwards [hh,h.before hu,h.hit] with i hi hx ht
    have hr := hi.toBand.through (.inl ht) hx (.inl h.delay.even)
    rw [Shot.mass,mul_div_cancel_left₀ _ (S.w_pos hi.eps).ne'] at hr
    exact hr
  have ht := hd.add hc
  rw [zero_add] at ht
  apply ht.congr
  intro i
  ring

end Rescaled
end Timer
end ReturnLaws
