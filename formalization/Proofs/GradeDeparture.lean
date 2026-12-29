module

public import Statement
public import Proofs.GradeArrival

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The normalized physical column from the right exterior interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
variable {π₀ π₁ : Args q}
open Lyapunov

def refAmp (G : Graded n g q) (k : ℕ) (S : Scale q) (R₀ t : ℝ) :=
  G.modal k S t (G.reference k S R₀ t)

def departure (G : Graded n g q) (k : ℕ) (R₀ R : ℝ) (S : Scale q) (v : ℝ) :=
  (G.refAmp k S R₀ R)⁻¹ • G.unloadAt k S v (G.reference k S R₀ (S.t G.c v))

def sideCost (M : ℝ) := M^2 * (M*gain M*(forceCost M*steady M)+gain M*steady M)
def departureCost (M : ℝ) :=
  (2*transBound M) * (sideCost M + transError M*steady M*steady M*M) + transBound M*M
def departNorm (M : ℝ) := 2*transBound M*(M^3*steady M)

theorem departureCost_pos (hm : 0 < M) : 0 < departureCost M := by
  have := gain_pos hm
  have := transBound_pos M
  have := transError_pos hm
  have := steady_pos hm
  have := zero_lt_one.trans_le (forceCost_large hm)
  unfold departureCost sideCost
  positivity

theorem departNorm_pos (hm : 0 < M) : 0 < departNorm M := by
  have := transBound_pos M
  have := steady_pos hm
  unfold departNorm
  positivity

theorem tri {E : Type*} [NormedAddCommGroup E] {x y z : E} (h₁ : ‖x-y‖ ≤ C) (h₂ : ‖y-z‖ ≤ D) :
    ‖x-z‖ ≤ C+D := by
  rw [← dist_eq_norm] at *
  exact (dist_triangle ..).trans (add_le_add h₁ h₂)

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem ref_factor : 0 < G.refAmp k S R₀ R :=
  hb.ref_pos hb.right (right_mem_Icc.mpr hb.stretch.le)

theorem ref_factor_inv : ‖(G.refAmp k S R₀ R)⁻¹‖ ≤ 2*transBound M := by
  rw [Real.norm_of_nonneg (inv_pos.mpr hb.ref_factor).le,← one_div, div_le_iff₀ hb.ref_factor,
    mul_comm]
  have ht := transBound_pos M
  exact (div_le_iff₀ (by positivity : 0 < 2*transBound M)).mp
    (hb.ref_lower hb.right (right_mem_Icc.mpr hb.stretch.le))

theorem depart_size : ‖G.departure k R₀ R S v‖ ≤ departNorm M := by
  have hm := hb.pos
  have ht := transBound_pos M
  rw [departure,norm_smul]
  exact mul_le_mul hb.ref_factor_inv
    ((hb.v_end.unload_bound hb.short hb.cost hb.phys.tiny hb.out_right _).trans
      (mul_le_mul_of_nonneg_left
        (hb.ref_gauge hb.full_right (right_mem_Icc.mpr hb.full_right.span.le)) (by positivity)))
    (norm_nonneg _) (by positivity)

theorem ref_evol : G.outside k S (S.t G.c v) R (G.reference k S R₀ R) =
    G.reference k S R₀ (S.t G.c v) := by
  rw [reference,reference,← mul_apply_eq_comp,← hb.free hb.outgoing,← hb.free hb.right,
    hb.across_chain hb.v_in hb.right.right hb.upper,hb.free hb.full_right]

theorem ref_change :
    |G.refAmp k S R₀ (S.t G.c v) -
      Real.exp (∫ t in R..S.t G.c v, G.drift k S t) * G.refAmp k S R₀ R| ≤
      transError M*steady M*S.η*steady M := by
  have ht := transError_pos hb.pos
  have hs := steady_pos hb.pos
  have hv := hb.eta
  have hh := hb.move_error hb.outgoing (G.reference k S R₀ R)
  rw [hb.ref_evol] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hb.ref_gauge hb.right (right_mem_Icc.mpr hb.stretch.le)) (by positivity))

theorem ref_side :
    ‖G.unloadAt k S v (G.reference k S R₀ (S.t G.c v)) -
      G.refAmp k S R₀ (S.t G.c v) • (S.α^(k-1) •
        G.readCol k (sgn (v-G.c)) (S.ξ,S.e,v))‖ ≤ sideCost M * S.α^(k-1) * S.η := by
  have hm := hb.pos
  have ht := gain_pos hm
  have hs := steady_pos hm
  have hf := zero_lt_one.trans_le (forceCost_large hm)
  have he := hb.eta
  have ha := hb.alpha
  have hx := right_mem_Icc.mpr hb.full_right.span.le
  have hu := hb.ref_transverse hb.full_right hx
  have hv := hb.ref_bottom hb.full_right hx
  rw [← hb.short.out_apply hb.alpha hb.out_right hb.v_end.good,← map_smul,← map_sub]
  refine (hb.v_end.unload_split hb.short hb.cost hb.alpha hb.out_right _).trans ?_
  rw [map_sub,map_sub,map_smul,map_smul,pureCol,snd_upper hb.dim,fst_insert hb.dim,
    smul_zero,sub_zero,refAmp,← transverse_eq]
  refine (mul_le_mul_of_nonneg_left
    (max_le_max (mul_le_mul_of_nonneg_left hu (by positivity)) hv) (sq_nonneg M)).trans ?_
  unfold sideCost
  rw [mul_max_of_nonneg _ _ (sq_nonneg M)]
  apply max_le
  · ring_nf
    exact le_add_of_nonneg_left (by positivity)
  · ring_nf
    exact le_add_of_nonneg_right (by positivity)


theorem ref_transport :
    ‖G.unloadAt k S v (G.reference k S R₀ (S.t G.c v)) -
      (Real.exp (∫ t in R..S.t G.c v, G.drift k S t) * G.refAmp k S R₀ R) •
        (S.α^(k-1) • G.readCol k (sgn (v-G.c)) (S.ξ,S.e,v))‖ ≤
      (sideCost M + transError M*steady M*steady M*M) * S.α^(k-1) * S.η := by
  have hx := hb.alpha
  have hm := hb.pos
  have hh := hb.eta
  have ht := transError_pos hm
  have hs := steady_pos hm
  refine (tri (D := transError M*steady M*S.η*steady M*(S.α^(k-1)*M)) hb.ref_side ?_).trans_eq ?_
  · rw [← sub_smul,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hb.ref_change (mul_le_mul_of_nonneg_left hb.v_end.read_col (by positivity))
      (by positivity) (by positivity)
  ring

theorem departure_error :
    ‖G.departure k R₀ R S v - S.α^(k-1) • (G.bRight k S v R • G.column S.ξ v)‖ ≤
      departureCost M * S.α^(k-1) * S.η := by
  let w := Real.exp (∫ t in R..S.t G.c v, G.drift k S t)
  let Y := G.readCol k (sgn (v-G.c)) (S.ξ,S.e,v)
  have hp := hb.alpha
  have hm := hb.pos
  have ht := transBound_pos M
  have hv := hb.eta
  have hx := mul_le_mul hb.ref_factor_inv hb.ref_transport (norm_nonneg _) (by positivity)
  rw [← norm_smul,smul_sub,smul_smul _ (_ * G.refAmp _ _ _ _),mul_left_comm,
    inv_mul_cancel₀ hb.ref_factor.ne',mul_one] at hx
  have hy : ‖w • (S.α^(k-1) • Y) - S.α^(k-1) • (G.bRight k S v R • G.column S.ξ v)‖ ≤
      S.α^(k-1) * (transBound M * (M*S.η)) := by
    rw [bRight,mul_smul,smul_comm w,← smul_sub,← smul_sub,norm_smul,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ S.α^(k-1)),
      Real.norm_of_nonneg (show 0 ≤ w from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb.drift_out.2
      (hb.v_end.col_diff.trans (mul_le_mul_of_nonneg_left hb.phys.tiny.e_eta hm.le))
      (norm_nonneg _) ht.le) (by positivity)
  exact (tri hx hy).trans_eq (by unfold departureCost; ring)

end Buffer
end Graded
end ReturnLaws
