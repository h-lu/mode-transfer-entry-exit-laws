module

public import Statement
public import Proofs.GradeResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Physical rank-one product with an arbitrary exponential residual -/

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

def edgeColumn (G : Graded n g q) (k : ℕ) (R : ℝ) (S : Scale q) (v : ℝ) :=
  S.α^(k-1) • (G.bRight k S v R • G.column S.ξ v)

def pairCost (M : ℝ) :=
  loadCost M * departureCost M + arrivalCost M * (edgeCost M*M)
def mapCost (M : ℝ) := 1 + pairCost M * edgeCost M^2

theorem pairCost_pos (hm : 0 < M) : 0 < pairCost M :=
  add_pos (mul_pos (loadCost_pos hm) (departureCost_pos hm))
    (mul_pos (arrivalCost_pos hm) (mul_pos (edgeCost_pos hm) hm))

theorem mapCost_one (hm : 0 < M) : 1 ≤ mapCost M :=
  le_add_of_nonneg_right (mul_nonneg (pairCost_pos hm).le (sq_nonneg _))

theorem mapCost_pos (hm : 0 < M) : 0 < mapCost M := zero_lt_one.trans_le (mapCost_one hm)

namespace Buffer
variable (hb : G.Buffer k a b h R₀ C₀ M C K R CK S u v)
include hb

theorem edgeColumn_bound : ‖G.edgeColumn k R S v‖ ≤ S.α^(k-1) * (edgeCost M*M) := by
  have hp := edgeCost_pos hb.pos
  have ha := hb.alpha
  rw [edgeColumn,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S.α^(k-1)),
    Real.norm_of_nonneg (((one_div_pos.mpr hp).trans_le hb.b_right.1).le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hb.b_right.2 hb.v_end.col (norm_nonneg _)
    hp.le) (by positivity)

theorem pair_error (y : Vec n) :
    ‖G.arrival k R₀ C₀ R S u y • G.departure k R₀ R S v -
      (G.bLeft k S u R * G.row S.ξ u y) • G.edgeColumn k R S v‖ ≤
        pairCost M * S.α^(k-1) * S.η * ‖y‖ := by
  have h₁ := mul_le_mul (hb.arrival_bound y) hb.departure_error (norm_nonneg _)
    ((abs_nonneg _).trans (hb.arrival_bound y))
  rw [← Real.norm_eq_abs,← norm_smul,smul_sub] at h₁
  have h₂ := mul_le_mul (hb.arrival_error y) hb.edgeColumn_bound (norm_nonneg _)
    ((abs_nonneg _).trans (hb.arrival_error y))
  rw [← Real.norm_eq_abs,← norm_smul,sub_smul] at h₂
  exact (tri h₁ h₂).trans_eq (by unfold pairCost; ring)

theorem approx_apply (y : Vec n) :
    G.approx k R₀ C₀ R CK S u v y = G.central k R₀ C₀ R CK S •
      ((G.bLeft k S u R * G.row S.ξ u y) • G.edgeColumn k R S v) := by
  rw [approx,hb.b_factor,smul_apply,Tstar,outer,ContinuousLinearMap.smulRight_apply,edgeColumn]
  simp only [smul_smul]
  congr 1
  ring

theorem scaled_pair_error (y : Vec n) :
    ‖(G.arrival k R₀ C₀ R S u y * G.central k R₀ C₀ R CK S) • G.departure k R₀ R S v -
      G.approx k R₀ C₀ R CK S u v y‖ ≤
      pairCost M * edgeCost M^2 * S.α^(k-1) *
        (|G.B k S u v R * G.central k R₀ C₀ R CK S| * S.η) * ‖y‖ := by
  rw [hb.approx_apply,mul_comm (G.arrival _ _ _ _ _ _ _),mul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_mul]
  have hf := mul_le_mul_of_nonneg_right hb.b_comp.2.1 (abs_nonneg (G.central k R₀ C₀ R CK S))
  rw [one_mul] at hf
  exact (mul_le_mul hf (hb.pair_error y) (norm_nonneg _) ((abs_nonneg _).trans hf)).trans_eq
    (by ring)


theorem map_error (hres : residualCost M * price k M C S * slack K S.η ≤
      S.α^(k-1) * Real.exp (-K/S.η)) :
    ‖G.Vplus k R₀ C₀ S v u - G.approx k R₀ C₀ R CK S u v‖ ≤
      mapCost M * S.α^(k-1) *
        (|G.B k S u v R * G.central k R₀ C₀ R CK S| * S.η + Real.exp (-K/S.η)) := by
  have hm := hb.pos
  have hp := mapCost_pos hm
  have ha := hb.alpha
  have he := hb.eta
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [sub_apply,mul_add,add_mul]
  have h₁ := (hb.residual y).trans (mul_le_mul_of_nonneg_right (hres.trans
    (show S.α^(k-1)*Real.exp (-K/S.η) ≤ mapCost M*S.α^(k-1)*Real.exp (-K/S.η) by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (mapCost_one hm)) (by positivity))) (norm_nonneg _))
  rw [add_comm]
  refine (tri h₁ (hb.scaled_pair_error y)).trans (add_le_add le_rfl ?_)
  have h : pairCost M * edgeCost M^2 ≤ mapCost M := le_add_of_nonneg_left zero_le_one
  gcongr

theorem test_error (hres : residualCost M * price k M C S * slack K S.η ≤
      S.α^(k-1) * Real.exp (-K/S.η)) :
    |G.tested k R₀ C₀ S u v - G.B k S u v R * G.central k R₀ C₀ R CK S| ≤
      M^2 * mapCost M * (|G.B k S u v R * G.central k R₀ C₀ R CK S| * S.η +
        Real.exp (-K/S.η)) := by
  have ha := pow_pos hb.alpha (k-1)
  have ht := Ends.test_id hb.u_end.valid hb.v_end.valid hb.u_end.split hb.v_end.split hb.dim
  have hh := (hb.test_bound hb.ends _).trans
    (mul_le_mul_of_nonneg_left (hb.map_error hres) (sq_nonneg M))
  rw [test,sub_apply,map_sub,approx,smul_apply,map_smul,smul_eq_mul,← test,← test,ht,mul_one] at hh
  rw [tested,div_sub' ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha,← mul_assoc (S.α^(k-1))]
  exact hh.trans_eq (by ring)

end Buffer
end Graded
end ReturnLaws
