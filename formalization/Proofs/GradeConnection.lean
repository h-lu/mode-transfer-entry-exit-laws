module

public import Statement
public import Proofs.GradeExterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Logarithmic derivative of the second dilation, with both signs -/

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

def conn (G : Graded n g q) (t : ℝ) := |t| • G.connection t

def shapeConn (G : Graded n g q) (σ : ℝ) :=
  diagOp (fun i => -σ * (G.power σ i : ℝ))

theorem power_sign (G : Graded n g q) (ht : t ≠ 0) (i : Fin g) :
    G.power (sgn t) i = G.power t i := by
  rcases lt_or_gt_of_ne ht with h|h
  · simp [power,h,sgn,Real.sign_of_neg h]
  simp [power,h.not_gt,sgn,Real.sign_of_pos h,not_lt.mpr zero_le_one]

theorem conn_eq (G : Graded n g q) (ht : t ≠ 0) :
    G.conn t = (1/|t|) • G.shapeConn (sgn t) := by
  have ha := abs_pos.mpr ht
  apply mat_injective
  ext i j
  by_cases hij : i = j
  · subst j
    simp [conn,shapeConn,diagOp,connection,G.power_sign ht]
    field_simp
    rw [sq_abs]
    ring
  simp [conn,shapeConn,diagOp,connection,hij]

theorem conn_bound (G : Graded n g q) :
    ∀ᶠ C : ℝ in atTop, ∀ t : ℝ, t ≠ 0 → ‖G.conn t‖ ≤ C/|t| := by
  filter_upwards [(eventually_all_finite sides_finite).mpr (fun σ _ =>
    eventually_ge_atTop ‖G.shapeConn σ‖)] with C hc t ht
  rw [G.conn_eq ht,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/|t|),
    one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hc _ (side_mem ht)) (abs_nonneg _)

theorem conn_smooth (G : Graded n g q) (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ G.conn t := by
  have hh : ContDiffAt ℝ ∞ (fun x : ℝ => 1/|x|) t :=
    contDiffAt_const.div (abs_smooth ht) (abs_ne_zero.mpr ht)
  apply (hh.smul (contDiffAt_const (c := G.shapeConn (sgn t)))).congr_of_eventuallyEq
  filter_upwards [constant_side ht] with y hy
  rw [G.conn_eq hy.1,hy.2.1]
  rfl

theorem diag_apply (d : Fin g → ℝ) (z : Vec g) (i : Fin g) :
    diagOp d z i = d i * z i := by
  rw [mat_apply,mat_diag,Matrix.mulVec_diagonal]

theorem conn_lo (G : Graded n g q) (ht : t < 0) :
    G.conn t (axis G.lo) = 0 := by
  ext i
  rw [conn,smul_apply,PiLp.smul_apply]
  unfold connection
  change |t| • diagOp _ (axis G.lo) i = _
  rw [diag_apply]
  by_cases h : i = G.lo
  · simp [h,power,ht]
  simp [axis,h]

theorem conn_hi (G : Graded n g q) (ht : 0 < t) (z : Vec g) :
    coordinate G.hi (G.conn t z) = 0 := by
  rw [coordinate_apply,conn,smul_apply,PiLp.smul_apply]
  unfold connection
  change |t| • diagOp _ z G.hi = _
  rw [diag_apply]
  simp [power,ht.not_gt]


theorem outer_column_deriv (G : Graded n g q) (ht : t ≠ 0) (z : Vec g) (i : Fin g) :
    HasDerivAt (fun x => G.outerD x z i)
      (-G.outerD t (G.conn t z) i) t := by
  have ha := abs_ne_zero.mpr ht
  let f : ℝ → ℝ := fun x => |x| ^ G.power t i * z i
  have hd := ((hasDerivAt_zpow (G.power t i) |t| (Or.inl ha)).comp t
    (abs_rate ht)).mul_const (z i)
  have he : (fun x => G.outerD x z i) =ᶠ[𝓝 t] f := by
    filter_upwards [constant_side ht] with x hx
    change diagOp (fun j => |x| ^ G.power x j) z i = f x
    rw [diag_apply]
    simp only [power,f,hx.2.2]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  change _ = -diagOp (fun j => |t| ^ G.power t j) (G.conn t z) i
  rw [diag_apply,G.conn_eq ht,shapeConn,smul_apply,PiLp.smul_apply,diag_apply,smul_eq_mul,
    G.power_sign ht,zpow_sub₀ ha,zpow_one]
  ring

theorem outer_deriv (G : Graded n g q) (ht : t ≠ 0) :
    HasDerivAt G.outerD (-(G.outerD t * G.conn t)) t := by
  have hd := ((G.outer_smooth ht).differentiableAt (by simp)).hasDerivAt
  apply hd.congr_deriv
  ext z i
  have hh := (coordinate i).hasFDerivAt.comp_hasDerivAt t
    (hd.clm_apply (hasDerivAt_const t z))
  have he := hh.unique (G.outer_column_deriv ht z i)
  simp only [coordinate_apply,map_zero,add_zero] at he
  rw [neg_apply,mul_apply_eq_comp,PiLp.neg_apply,he]

theorem outer_inv_deriv (G : Graded n g q) (ht : t ≠ 0) :
    HasDerivAt (fun t => (G.outerD t).inverse)
      (G.conn t * (G.outerD t).inverse) t := by
  have h := G.outer_deriv ht
  have hi := G.outer_valid ht
  apply (inv_deriv h.differentiableAt (inversePair_iff.mp hi)).congr_deriv
  rw [h.deriv,op_mul_neg,← mul_assoc,hi.2,one_mul,op_neg_mul,neg_neg]

end Graded
end ReturnLaws

