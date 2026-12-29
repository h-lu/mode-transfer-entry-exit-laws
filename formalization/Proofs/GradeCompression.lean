module

public import Statement
public import Proofs.GradeAlign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exponential suppression of the part independent of the transported line -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
open Lyapunov
namespace RegularTail
variable (hT : G.RegularTail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem reject_estimate (hZ : G.Travels k S σ u v Z)
    (hB : ∀ x ∈ Icc u v, gauge g (G.reject k S u Z x) ≤ C*trail M S.η u x)
    (ht : t ∈ Icc u v) :
    gauge g (G.reject k S u Z t) ≤
      M*gauge g (G.reject k S u Z u)*fade M S.η 1 u t +
        gain M*S.η*(compressCost M*C*trail M S.η u t) := by
  have he := hT.phys.tiny.eta_pos
  have hp := hT.pos
  have hf := compressCost_pos hp
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((gauge_nonneg _ _).trans
    (hB _ ht)) (trail_pos ..)
  have hh := Envelope.trail_mul (a := u) (b := v) (K := M) he (mul_nonneg hf.le hc)
  have hh' (x) (hx : x ∈ Icc u v) :
      compressCost M * gauge g (G.reject k S u Z x) ≤ compressCost M*C*trail M S.η u x := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB _ hx) hf.le
  apply max_le
  · refine (hT.top_estimate hw (P := high g (G.reject k S u Z)) ht hh ?_).trans ?_
    · intro x hx
      obtain ⟨z,hd,hz⟩ := hT.reject_upper hw hZ hx
      exact ⟨z,hd,hz.trans (hh' _ hx)⟩
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le) (fade_pos ..).le) le_rfl
  refine (hT.bot_estimate hw (P := low g (G.reject k S u Z)) ht hh ?_).trans ?_
  · intro x hx
    obtain ⟨z,hd,hz⟩ := hT.reject_lower hw hZ hx
    exact ⟨z,hd,hz.trans (hh' _ hx)⟩
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le) (fade_pos ..).le) le_rfl

theorem reject_decay (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    gauge g (G.reject k S u Z t) ≤
      2*M*(1+M)*gauge g (Z u) * trail M S.η u t := by
  have hc : Continuous (trail M S.η u) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv M S.η u x).continuousAt
  have hv := (hT.reject_cont hw hZ).div hc.continuousOn (fun _ _ => (trail_pos ..).ne')
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hw.span.le) hv
  let C := gauge g (G.reject k S u Z x) / trail M S.η u x
  have hp := hT.pos
  have hC := div_nonneg (gauge_nonneg g (G.reject k S u Z x)) (trail_pos M S.η u x).le
  have hb (z) (hz : z ∈ Icc u v) : gauge g (G.reject k S u Z z) ≤ C * trail M S.η u z :=
    (div_le_iff₀ (trail_pos ..)).mp (hmax hz)
  have h := hT.reject_estimate hw hZ hb hx
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (hT.reject_start hw Z) hp.le)
    (fade_trail hp hT.phys.tiny.eta_pos hx.1) (fade_pos ..).le
    (mul_nonneg hp.le (mul_nonneg (by positivity) (gauge_nonneg _ _)))
  have h₂ := mul_le_mul_of_nonneg_right hT.damped (mul_nonneg hC (trail_pos M S.η u x).le)
  have h₃ : C * trail M S.η u x = gauge g (G.reject k S u Z x) :=
    div_mul_cancel₀ _ (trail_pos ..).ne'
  refine (hb t ht).trans (mul_le_mul_of_nonneg_right ?_ (trail_pos ..).le)
  apply le_of_mul_le_mul_right _ (trail_pos M S.η u x)
  change 0 ≤ C at hC
  change gain M * compressCost M * S.η * (C * _) ≤ 1/2 * (C * _) at h₂
  linarith only [h,h₁,h₂,h₃]

theorem ref_amplitude (ht : t ∈ Icc u v) :
    |G.modal k S t (G.reference k S u t) - Real.exp (∫ x in u..t, G.drift k S x)| ≤
      transError M * steady M * S.η := by
  have hl := hw.loc _ (left_mem_Icc.mpr hw.span.le)
  have he := hT.amplitude hw (hT.ref_travels hw) ht
  rwa [hT.ref_initial hw,hT.modal_col hl,mul_one,hT.pure_gauge hl,mul_one] at he

theorem ratio_error (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    |G.ratio k S u Z t - G.modal k S u (Z u)| ≤
      (2*transBound M * (transError M*steady M) * (1+M)) * S.η * gauge g (Z u) := by
  have hl := hw.loc _ (left_mem_Icc.mpr hw.span.le)
  have hm := hT.amplitude hw hZ ht
  have hh := hT.ref_amplitude hw ht
  have hp := hT.ref_pos hw ht
  have he := hT.modal_bound hl (Z u)
  have hb := transBound_pos M
  let d := G.modal k S t (G.reference k S u t)
  let w := Real.exp (∫ x in u..t, G.drift k S x)
  let c := G.modal k S u (Z u)
  let m := G.modal k S t (Z t)
  have h₁ : |(m-w*c) - (d-w)*c| ≤
      transError M * steady M * S.η * gauge g (Z u) + transError M * steady M * S.η *
        (M*gauge g (Z u)) := by
    refine (abs_sub ..).trans (add_le_add hm ?_)
    rw [abs_mul]
    exact mul_le_mul hh he (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [show (m-w*c)-(d-w)*c = m-d*c by ring] at h₁
  change |m/d-c| ≤ _
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_div₀ ((abs_nonneg _).trans h₁) h₁ (by positivity) (hT.ref_lower hw ht)).trans_eq ?_
  rw [one_div,div_inv_eq_mul]
  ring

theorem ref_transverse (ht : t ∈ Icc u v) :
    ‖G.transverse k S t (G.reference k S u t)‖ ≤ gain M*S.η*(forceCost M*steady M) := by
  have hl := hw.loc _ (left_mem_Icc.mpr hw.span.le)
  have hn : G.transverse k S u (G.pureCol k S u) = 0 := by
    rw [transverse_eq,hT.modal_col hl,one_smul,pureCol,fst_insert hT.dim,sub_self]
  have h := hT.transverse_decay hw (hT.ref_travels hw) (fun _ hx => hT.ref_gauge hw hx) ht
  rw [hT.ref_initial hw,hn,norm_zero,mul_zero,zero_mul,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg
    (zero_le_one.trans (forceCost_large hT.pos)) (steady_pos hT.pos).le)
    (hT.radius (hw.loc _ ht))) (mul_nonneg (gain_pos hT.pos).le hT.phys.tiny.eta_pos.le))

theorem ref_bottom (ht : t ∈ Icc u v) :
    ‖sndC g n (G.reference k S u t)‖ ≤ gain M*S.η*(S.α^(k-1)*steady M) := by
  have h := hT.bottom_decay hw (hT.ref_travels hw) (fun _ hx => hT.ref_gauge hw hx) ht
  rw [hT.ref_initial hw,pureCol,snd_upper hT.dim,norm_zero,mul_zero,zero_mul,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg
    (pow_nonneg hT.phys.tiny.pos.le _) (steady_pos hT.pos).le) (hT.radius (hw.loc _ ht)))
    (mul_nonneg (gain_pos hT.pos).le hT.phys.tiny.eta_pos.le))

end RegularTail
end Graded
end ReturnLaws
