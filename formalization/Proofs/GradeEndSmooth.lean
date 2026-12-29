module

public import Statement
public import Proofs.GradeEndView

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth physical row and column comparisons including the full reduction frame -/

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
variable {π₀ π₁ : Args q}

structure EndSmooth (G : Graded n g q) (k : ℕ) (σ x : ℝ) : Prop where
  ne : x ≠ G.c
  frame : ContDiffAt ℝ ∞ (G.frameAt (gradeOrder k)) (0,0,x)
  inv : (G.frameAt (gradeOrder k) (0,0,x)).IsInvertible
  model : ContDiffAt ℝ ∞ (G.endModel k) (0,0,x)
  good : G.EndGood k σ (0,0,x)

theorem endScale_smooth (G : Graded n g q) (hx : x ≠ G.c) :
    ContDiffAt ℝ ∞ (fun p : Args q => G.endScale p.2.2) (0,0,x) :=
  (G.outer_smooth (sub_ne_zero.mpr hx)).comp (0,0,x)
    (f := fun p : Args q => p.2.2-G.c) (by fun_prop)

theorem endScale_inv_smooth (G : Graded n g q) (hx : x ≠ G.c) :
    ContDiffAt ℝ ∞ (fun p : Args q => (G.endScale p.2.2).inverse) (0,0,x) :=
  (inversePair_iff.mp (G.end_valid hx)).contDiffAt_map_inverse.comp (0,0,x)
    (f := fun p : Args q => G.endScale p.2.2) (G.endScale_smooth hx)

theorem Short.end_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (hn : x ≠ G.c) :
    G.EndSmooth k (sgn (x-G.c)) x := by
  have hr := (hs.near hx (gradeOrder k)).self_of_nhds.2 (gradeOrder k) le_rfl
  refine ⟨hn,hr.basis_smooth,hr.invertible,?_,hs.end_good hx hn⟩
  have hh : ContDiffAt ℝ ∞ (fun p : Args q => 1/|p.2.2-G.c|) (0,0,x) :=
    contDiffAt_const.div ((abs_smooth (sub_ne_zero.mpr hn)).comp (0,0,x)
      (f := fun p : Args q => p.2.2-G.c) (by fun_prop)) (abs_ne_zero.mpr (sub_ne_zero.mpr hn))
  exact hh.smul (((G.endScale_inv_smooth hn).mul
    ((hr.reduced_smooth 0).sub (contDiffAt_const (c := G.lc • (1:Op g))))).mul
    (G.endScale_smooth hn))

def coldRow (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  (G.endFactor k σ (zeroArg p))⁻¹ • G.readRow k σ (zeroArg p)
def coldCol (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  G.endFactor k σ (zeroArg p) • G.readCol k σ (zeroArg p)

theorem zeroArg_cd (q : ℕ) : ContDiff ℝ ∞ (zeroArg (q := q)) := by unfold zeroArg; fun_prop

theorem cold_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Args q → E} (h : ContDiffAt ℝ ∞ F (0,0,x)) :
    ContDiffAt ℝ ∞ (fun p => F (zeroArg p)) (0,0,x) :=
  h.comp (0,0,x) (zeroArg_cd q).contDiffAt

namespace EndSmooth
variable (h : G.EndSmooth k σ x)
include h

theorem inverse : ContDiffAt ℝ ∞ (fun p => (G.frameAt (gradeOrder k) p).inverse) (0,0,x) :=
  h.inv.contDiffAt_map_inverse.comp _ h.frame

theorem nearby : ∀ᶠ p in 𝓝 ((0:Vec q),0,x), G.EndGood k σ p := by
  obtain ⟨γ,hg,he⟩ := (Good.local_choice h.good).2
  exact h.model.continuousAt.eventually (he.mono fun _ hh => hh.mono hg.le)

theorem pair : ContDiffAt ℝ ∞ (G.endPair k σ) (0,0,x) :=
  (Good.local_choice h.good).1.comp _ h.model

theorem factor : ContDiffAt ℝ ∞ (G.endFactor k σ) (0,0,x) := by
  have ht := (G.orient σ).contDiff.contDiffAt.comp ((0:Vec q),(0:ℝ),x) h.pair
  unfold endFactor
  by_cases hσ : σ < 0
  · simp only [ite_eq_left hσ]
    exact ht.inv (Good.selected h.good).2.ne'
  simp only [ite_eq_right hσ]
  exact ht

theorem col : ContDiffAt ℝ ∞ (G.readCol k σ) (0,0,x) :=
  h.frame.clm_apply (contDiffAt_const.clm_apply ((G.endScale_smooth h.ne).clm_apply h.pair.fst))

theorem row : ContDiffAt ℝ ∞ (G.readRow k σ) (0,0,x) :=
  ((h.pair.snd.clm_comp (G.endScale_inv_smooth h.ne)).clm_comp
    (contDiffAt_const (c := fstC g n))).clm_comp h.inverse

theorem pairing_in : ContDiffAt ℝ ∞ (G.inPair k σ) (0,0,x) :=
  h.pair.snd.clm_apply (cold_smooth h.pair).fst

theorem pairing_out : ContDiffAt ℝ ∞ (G.outPair k σ) (0,0,x) :=
  (cold_smooth h.pair).snd.clm_apply h.pair.fst

theorem factor_inv :
    ContDiffAt ℝ ∞ (fun p => (G.endFactor k σ (zeroArg p))⁻¹) (0,0,x) :=
  (cold_smooth h.factor).inv (endFactor_pos h.good).ne'

theorem factor_in : ContDiffAt ℝ ∞ (G.inCo k σ) (0,0,x) :=
  (cold_smooth h.factor).mul h.pairing_in

theorem factor_out : ContDiffAt ℝ ∞ (G.outCo k σ) (0,0,x) := h.factor_inv.mul h.pairing_out

theorem row_zero : ContDiffAt ℝ ∞ (G.coldRow k σ) (0,0,x) :=
  h.factor_inv.smul (cold_smooth h.row)

theorem col_zero : ContDiffAt ℝ ∞ (G.coldCol k σ) (0,0,x) :=
  (cold_smooth h.factor).smul (cold_smooth h.col)

theorem diff_in : ContDiffAt ℝ ∞ (G.inDiff k σ) (0,0,x) :=
  h.row.sub (h.pairing_in.smul (cold_smooth h.row))

theorem diff_out : ContDiffAt ℝ ∞ (G.outDiff k σ) (0,0,x) :=
  h.col.sub (h.pairing_out.smul (cold_smooth h.col))

theorem tests : ∀ᶠ p in 𝓝 ((0:Vec q),(0:ℝ),x),
    G.EndGood k σ p ∧ 0 < G.inCo k σ p ∧ 0 < G.outCo k σ p :=
  h.nearby.and ((h.factor_in.continuousAt.eventually (lt_mem_nhds h.good.coeffs.1)).and
    (h.factor_out.continuousAt.eventually (lt_mem_nhds h.good.coeffs.2)))

end EndSmooth
end Graded
end ReturnLaws
