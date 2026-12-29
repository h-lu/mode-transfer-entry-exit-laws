module

public import Statement
public import Proofs.LatePower
public import Proofs.MassTune

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The factored contact rate and nonsingular equilibrium equation -/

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

structure RateFactor (S : Shot s) (g : ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ g S.D.P.b
  value : g S.D.P.b = S.D.n*|S.D.α|
  eq : ∀ᶠ x in 𝓝 S.D.P.b, S.D.P.lam x = -((x-S.D.P.b)^(S.D.n-1)*g x)

theorem rate_factor (hs : S.Stage) (hn : Even S.D.n) : ∃ g, RateFactor S g := by
  obtain ⟨g,hg,he,hb⟩ := smooth_power_factor (hs.regular.action.eventually hs.regular.center)
    hs.regular.zeros
  change g S.D.P.b = S.D.α at hb
  let L := fun x => -((S.D.n:ℝ)*g x + (x-S.D.P.b)*deriv g x)
  refine ⟨L,?_,?_,?_⟩
  · have h1 := hg.self_of_nhds
    exact ((contDiffAt_const.mul h1).add ((contDiffAt_id.sub contDiffAt_const).mul
      (cd_deriv h1 (by simp)))).neg
  · simp only [L,hb,sub_self,zero_mul,add_zero]
    rw [← mul_neg,hs.even_sign hn,neg_neg,abs_neg,abs_abs]
  filter_upwards [he.eventually_nhds,hg,eventually_mem_set.mpr
    (Icc_mem_nhds hs.regular.span.1 hs.regular.span.2)] with x he' hx hz
  have hd := (((hasDerivAt_id' x).sub_const S.D.P.b).pow S.D.n).fun_mul
    (hx.differentiableAt (by simp)).hasDerivAt
  have ht := (hs.regular.data hz).2.2.unique (hd.congr_of_eventuallyEq he')
  rw [ht,Pi.pow_apply,show (x-S.D.P.b)^S.D.n = (x-S.D.P.b)^(S.D.n-1)*(x-S.D.P.b)
    by rw [← pow_succ,hs.succ]]
  unfold L
  ring

namespace RateFactor
variable (h : RateFactor S g) (hs : S.Stage)
include h hs

theorem pos : 0 < g S.D.P.b := by rw [h.value]; exact mul_pos hs.n_cast (abs_pos.mpr hs.α_ne)
theorem near : ∀ᶠ x in 𝓝 S.D.P.b, 0 < g x :=
  h.smooth.continuousAt.eventually (lt_mem_nhds (h.pos hs))

theorem negative : ∀ᶠ x in 𝓝[>] S.D.P.b, S.D.P.lam x < 0 := by
  filter_upwards [h.eq.filter_mono nhdsWithin_le_nhds,(h.near hs).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x he hl hx
  rw [he]
  exact neg_neg_of_pos (mul_pos (pow_pos (sub_pos.mpr hx) _) hl)

def normalized (G : Graph s) (S : Shot s) (g : ℝ → ℝ) (z : Plane × ℝ) :=
  z.2^S.D.p * G.coeff S 0 z.1.1 (z.1.2*z.2) - g z.1.1

omit hs in
theorem normalized_smooth (hg : G.Germ S) (a : ℝ) :
    ContDiffAt ℝ 2 (normalized G S g) ((S.D.P.b,0),a) := by
  have hh : ContDiffAt ℝ 2 (fun z : Plane × ℝ => (z.1.1,z.1.2*z.2))
      ((S.D.P.b,0),a) := by fun_prop
  have hc := hg.coefficient.of_le (m := 2) (by norm_num)
  have hd : ContDiffAt ℝ 2 (fun z : Plane × ℝ => G.coeff S 0 z.1.1 (z.1.2*z.2))
      ((S.D.P.b,0),a) := by
    apply ContDiffAt.comp (g := slice (G.coeff S) 0)
      (f := fun z : Plane × ℝ => (z.1.1,z.1.2*z.2)) _ _ hh
    simpa only [zero_mul] using hc
  exact ((contDiffAt_snd.pow _).mul hd).sub ((h.smooth.of_le (m := 2) (by simp)).comp _
    (f := fun z : Plane × ℝ => z.1.1) contDiffAt_fst.fst)


theorem solve (hg : G.Germ S) (hc : 0 < S.D.c) :
    ∃ U : Plane → ℝ, ContDiffAt ℝ 2 U (S.D.P.b,0) ∧ 0 < U (S.D.P.b,0) ∧
      ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), normalized G S g (z,U z) = 0 := by
  let a := (g S.D.P.b / S.D.c)^(1/(S.D.p:ℝ))
  have ha := Real.rpow_pos_of_pos (div_pos (h.pos hs) hc) (1/(S.D.p:ℝ))
  have he : a^S.D.p * S.D.c = g S.D.P.b := by
    unfold a
    rw [one_div,Real.rpow_inv_natCast_pow (div_pos (h.pos hs) hc).le hs.p_pos.ne',
      div_mul_cancel₀ _ hc.ne']
  let z := ((S.D.P.b,(0:ℝ)),a)
  have hd := h.normalized_smooth hg a
  have hf : (fun u => normalized G S g ((S.D.P.b,0),u)) =
      fun u => u^S.D.p*S.D.c-g S.D.P.b := by
    funext u
    simp only [normalized,zero_mul,hg.leading]
  have hi : (fderiv ℝ (normalized G S g) z ∘L ContinuousLinearMap.inr ℝ Plane ℝ).IsInvertible := by
    have hu : HasFDerivAt (fun t => normalized G S g ((S.D.P.b,0),t))
        (fderiv ℝ (normalized G S g) z ∘L ContinuousLinearMap.inr ℝ Plane ℝ) a :=
      (hd.differentiableAt (by simp)).hasFDerivAt.comp a (f := fun t => ((S.D.P.b,0),t))
        ((hasFDerivAt_const (S.D.P.b,0) a).prodMk (hasFDerivAt_id _))
    rw [← hu.fderiv,hf]
    apply Oscillator.Atlas.scalar_inverse
    have hh := ((((hasDerivAt_id' a).pow S.D.p).mul_const S.D.c).sub_const (g S.D.P.b))
    change HasDerivAt (fun t => t^S.D.p*S.D.c-g S.D.P.b) _ a at hh
    rw [hh.deriv]
    have hh' : 0 < a := ha
    have hp := hs.p_cast
    positivity
  have hz : normalized G S g z = 0 := by
    simp only [z,normalized,zero_mul,hg.leading,he,sub_self]
  have hn : (2:ℕ∞ω) ≠ 0 := by norm_num
  refine ⟨hd.implicitFunction hn hi,hd.contDiffAt_implicitFunction hn hi,
    ha.trans_eq (hd.implicitFunction_apply_self hn hi).symm,?_⟩
  exact (hd.eventually_apply_implicitFunction hn hi).mono fun _ hh => hh.trans hz

end RateFactor
end Graph
end ReturnLaws

