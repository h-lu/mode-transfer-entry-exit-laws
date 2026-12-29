module

public import Statement
public import Proofs.GradeMargins
public import Proofs.GradeOutside

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact splitting into the transported line and its transverse coordinates -/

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

def modal (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (G.pRow k S t).comp (fstC g n)

def transverse (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  fstC g n - (G.modal k S t).smulRight (G.pCol k S t)

def pureCol (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  insertAt n g 0 (G.pCol k S t)

def modalSlope (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  (deriv (G.pRow k S) t).comp (fstC g n) + (G.pRow k S t).comp (G.topForce k S t)

def transverseForce (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  G.topForce k S t - ((G.modalSlope k S t).smulRight (G.pCol k S t) +
    (G.modal k S t).smulRight (deriv (G.pCol k S) t))

theorem transverse_eq (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) (y : Vec n) :
    G.transverse k S t y = fstC g n y - G.modal k S t y • G.pCol k S t := rfl

theorem modal_eq (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) (y : Vec n) :
    G.modal k S t y = G.pRow k S t (fstC g n y) := rfl

theorem split_gauge (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) (y : Vec n)
    (hg : g ≤ n) :
    gauge g (y - G.modal k S t y • G.pureCol k S t) =
      max ‖G.transverse k S t y‖ ‖sndC g n y‖ := by
  rw [gauge,map_sub,map_sub,map_smul,map_smul,pureCol,fst_insert hg,snd_upper hg,
    smul_zero,sub_zero,transverse_eq]

theorem Travels.gauge_cont (hZ : G.Travels k S σ u v Z) :
    ContinuousOn (fun t => gauge g (Z t)) (Icc u v) := by
  have ht : ContinuousOn (high g Z) (Icc u v) := fun t h => (hZ.top _ h).continuousWithinAt
  have hb : ContinuousOn (low g Z) (Icc u v) := fun t h => (hZ.bot _ h).continuousWithinAt
  exact ht.norm.sup hb.norm

namespace Exterior
variable (hE : G.Exterior k a b R₀ M S)
include hE

theorem dim : g ≤ n := hE.short.1.2.1

theorem modal_col (ht : G.There a b R₀ S t) :
    G.modal k S t (G.pureCol k S t) = 1 := by
  rw [modal_eq,pureCol,fst_insert hE.dim]
  exact (hE.line_data ht).2.2

theorem pure_gauge (ht : G.There a b R₀ S t) :
    gauge g (G.pureCol k S t) = 1 := by
  rw [gauge,pureCol,fst_insert hE.dim,snd_upper hE.dim,norm_zero,pCol,hE.column ht,
    max_eq_left zero_le_one]

theorem transverse_null (ht : G.There a b R₀ S t) (y : Vec n) :
    G.pRow k S t (G.transverse k S t y) = 0 := by
  rw [transverse_eq,map_sub,map_smul,(hE.line_data ht).2.2,smul_eq_mul,mul_one,
    modal_eq,sub_self]

theorem offset_null (ht : G.There a b R₀ S t) (y : Vec g) :
    G.pRow k S t (G.offset k S t y) = 0 := by
  have hh := congrArg (fun l : Row g => l y) (hE.line_data ht).2.1
  rw [offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,sub_eq_zero]
  exact hh

theorem top_transverse (ht : G.There a b R₀ S t) (hs : sgn t = σ) (y : Vec n) :
    G.topOp k S σ t (G.transverse k S t y) = G.offset k S t (fstC g n y) := by
  rw [hE.top_eq ht hs,damp,sub_apply,sub_apply,smul_apply,one_apply_eq_self,
    outer,ContinuousLinearMap.smulRight_apply,hE.transverse_null ht,zero_smul,sub_zero,
    transverse_eq,map_sub,map_smul,(hE.line_data ht).1,smul_sub,
    smul_comm (G.modal _ _ _ y),offset,sub_apply,smul_apply,one_apply_eq_self]
  abel

theorem modal_deriv (hw : G.Wing a b R₀ S σ u v) (hZ : G.Travels k S σ u v Z)
    (ht : t ∈ Icc u v) :
    HasDerivWithinAt (fun x => G.modal k S x (Z x)) (G.modalSlope k S t (Z t)) (Icc u v) t := by
  have hl := hw.loc _ ht
  have hd := ((hE.row_smooth hl).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    (s := Icc u v)
  apply (hd.clm_apply (hZ.top _ ht)).congr_deriv
  simp only [high,topRhs,modalSlope,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    map_add,map_smul,hE.offset_null hl,smul_zero,zero_add]

theorem transverse_deriv (hw : G.Wing a b R₀ S σ u v) (hZ : G.Travels k S σ u v Z)
    (ht : t ∈ Icc u v) :
    HasDerivWithinAt (fun x => G.transverse k S x (Z x))
      ((|t|/S.η) • G.topOp k S σ t (G.transverse k S t (Z t)) + G.transverseForce k S t (Z t))
      (Icc u v) t := by
  have hl := hw.loc _ ht
  have hd := ((hE.col_smooth hl).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    (s := Icc u v)
  have hm := hE.modal_deriv hw hZ ht
  apply ((hZ.top _ ht).fun_sub (hm.fun_smul hd)).congr_deriv
  simp only [topRhs,transverseForce,sub_apply,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    hE.top_transverse hl (hw.side _ ht)]
  abel

theorem modal_residual (hw : G.Wing a b R₀ S σ u v) (ht : t ∈ Icc u v) (y : Vec n) :
    G.modalSlope k S t y - G.drift k S t * G.modal k S t y =
      deriv (G.pRow k S) t (G.transverse k S t y) +
        G.pRow k S t (G.conn t (G.transverse k S t y)) +
        G.pRow k S t (G.topNoise k S t y) := by
  simp only [modalSlope,topForce,add_apply,ContinuousLinearMap.comp_apply,drift_regular,
    transverse_eq,map_add,map_sub,map_smul,hE.pair_deriv hw ht,smul_eq_mul]
  ring

end Exterior
end Graded
end ReturnLaws
