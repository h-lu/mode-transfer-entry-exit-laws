module

public import Statement
public import Proofs.ChainTerms

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The excess over the unperturbed leading rate -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}

theorem base_absc (hx : G.Shape x) (σ w : ℝ) :
    absc (G.limiting σ w x) = absc (σ • G.D₀ x) := by
  simp only [absc,limiting_cp hx]

theorem Short.envelope_eq (hs : G.Short k a b) (t : ℝ) :
    absc (t • G.D₀ G.c) = G.envelope t := by
  obtain ⟨hh,hu,hl⟩ := hs.1.2.2.2.2.2.2.2.2.2.1
  rw [envelope]
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have he := absc_scale G.dim_pos (-G.D₀ G.c) (neg_pos.mpr ht)
    rw [smul_neg,neg_smul,neg_neg,hl.absc_eq,neg_mul_neg] at he
    exact he.trans (max_eq_left (mul_le_mul_of_nonpos_left hh.le ht.le)).symm
  · have he := absc_scale G.dim_pos (0:Op g) (show (0:ℝ) < 2 by norm_num)
    rw [show (2:ℝ) • (0:Op g) = 0 from by ext y i; simp] at he
    rw [ht,op_zero_smul,zero_mul,zero_mul,max_self]
    linarith
  rw [absc_scale G.dim_pos _ ht,hu.absc_eq,max_eq_right (mul_le_mul_of_nonneg_left hh.le ht.le)]

def gainRate (G : Graded n g 0) (k m J : ℕ) (r t : ℝ) :=
  absc (G.innerModel k m J r t) - absc (t • G.D₀ (G.c + r^m*t))

theorem Powers.origin (hp : G.Powers k m J a b) (t : ℝ) :
    G.gainRate k m J 0 t = absc (G.modelLimit k m J t) - G.envelope t := by
  simp only [gainRate,zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul,add_zero,
    hp.short.envelope_eq,modelLimit]

theorem Short.gain_cont (hs : G.Short k a b) (hx : G.c + r^m*t ∈ Icc a b) (J : ℕ) :
    ContinuousAt (Function.uncurry (G.gainRate k m J)) (r,t) := by
  have hd := (hs.diag_smooth.at_point hx).comp (r,t)
    (f := fun z : ℝ × ℝ => G.c+z.1^m*z.2) (by fun_prop)
  have ht := (absc_continuous G.dim_pos)
  exact (ht.continuousAt.comp (hs.inner_smooth hx J).continuousAt).sub
    (ht.continuousAt.comp ((contDiffAt_snd.smul hd).continuousAt))

theorem Powers.origin_cont (hp : G.Powers k m J a b) : Continuous (G.gainRate k m J 0) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hx : G.c + (0:ℝ)^m*t ∈ Icc a b := by
    rw [zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul,add_zero]
    exact Ioo_subset_Icc_self hp.short.center
  exact (hp.short.gain_cont hx J).comp (f := fun x => ((0:ℝ),x)) (by fun_prop)

theorem Powers.current_cont (hp : G.Powers k m J a b) (hr : 0 < r) :
    ContinuousOn (G.gainRate k m J r) (Icc ((powered k m r).t G.c a) ((powered k m r).t G.c b)) := by
  have ha : 0 < (powered k m r).α := pow_pos hr _
  intro t ht
  have hx : G.c + r^m*t ∈ Icc a b := x_mem ha ht
  exact ((hp.short.gain_cont hx J).comp (f := fun x => (r,x)) (by fun_prop)).continuousWithinAt

theorem base_scaled (hx : G.Shape x) (ht : t ≠ 0) (w : ℝ) :
    absc (G.limiting (sgn t) w x) = absc (t • G.D₀ x) / |t| := by
  rw [base_absc hx,eq_div_iff (abs_pos.mpr ht).ne',mul_comm,← absc_scale G.dim_pos _
    (abs_pos.mpr ht),smul_smul,mul_comm |t|,sgn_mul_abs]

theorem gain_scaled (hx : G.Shape (G.c + r^m*t)) (ht : t ≠ 0) (k J : ℕ) :
    absc (G.tilted k m J r t) - absc (G.limiting (sgn t) (r^m*|t|) (G.c+r^m*t)) =
      G.gainRate k m J r t / |t| := by
  rw [tilted_absc _ _ _ _ _ ht,base_scaled hx ht,← sub_div,gainRate]


theorem Powers.core (hp : G.Powers k m J a b) (R : ℝ) (ht : 0 < tol) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (-R) R,
      |G.gainRate k m J r t - G.gainRate k m J 0 t| ≤ tol := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have hx : G.c + (0:ℝ)^m*t ∈ Icc a b := by
    rw [zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul,add_zero]
    exact Ioo_subset_Icc_self hp.short.center
  have h := ((hp.short.gain_cont hx J).sub
    (hp.origin_cont.continuousAt.comp (g := G.gainRate k m J 0)
      (f := Prod.snd) (x := (0,t)) continuousAt_snd)).abs
  exact (h.eventually (gt_mem_nhds (show
    |G.gainRate k m J 0 t - G.gainRate k m J 0 t| < tol by simpa using ht))).mono
      fun _ hu => le_of_lt hu

theorem base_zero (G : Graded n g 0) (J : ℕ) (ha : 0 < S.α)
    (hx : G.Shape (S.x G.c t)) :
    G.F J S 0 t = G.limiting t S.α (S.x G.c t) := by
  have hξ : S.ξ = 0 := Subsingleton.elim ..
  rw [F,hξ,star_zero,hx.1,add_comm (G.lc • (1 : Op g))]
  have hu : S.x G.c t - G.c = S.α*t := add_sub_cancel_left _ _
  rw [hu,add_right_comm,add_sub_cancel_right]
  apply mat_injective
  ext i p
  rw [G.weighted_entry ha,limiting]
  simp only [mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,mul_add,
    hx.scale_diag ha,hx.scale_upper]

theorem Powers.diff (hp : G.Powers k m J a b) (hr : 0 < r) (hx : x ∈ Icc a b) :
    G.rate J (powered k m r) x - G.lam 0 x =
      (powered k m r).α * G.gainRate k m J r ((powered k m r).t G.c x) := by
  let S := powered k m r
  let t := S.t G.c x
  have ha : 0 < S.α := pow_pos hr _
  have hw := hp.short.split.self_of_nhds x hx
  have hj : S.x G.c t ∈ Icc a b := by
    change S.x G.c (S.t G.c x) ∈ Icc a b
    rwa [Scale.x,Scale.t,mul_div_cancel₀ _ ha.ne',add_sub_cancel]
  have hh : G.lam 0 x = G.lc + S.α * G.f J S 0 t :=
    Split.frozen (S := S) hw hp.short.subdim ha J
  change G.rate J S x - G.lam 0 x = S.α * G.gainRate k m J r t
  have h₁ : G.F J S S.e t = G.innerModel k m J r t := hp.scaled (t := t) hr hj
  have h₂ : G.f J S S.e t - G.f J S 0 t = G.gainRate k m J r t := by
    unfold f
    rw [h₁,G.base_zero J ha (hp.short.shape hj),base_absc (hp.short.shape hj)]
    rfl
  rw [G.rate_eq ha,hh,← h₂,mul_sub,add_sub_add_left_eq_sub]

end Graded
end ReturnLaws
