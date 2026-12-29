module

public import Statement
public import Proofs.GradeEndLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two scalar factors and the conversion to physical rows and columns -/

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

def zeroArg (p : Args q) : Args q := (p.1,0,p.2.2)
def inPair (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  (G.endPair k σ p).2 (G.endPair k σ (zeroArg p)).1
def outPair (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  (G.endPair k σ (zeroArg p)).2 (G.endPair k σ p).1

def inCo (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  G.endFactor k σ (zeroArg p) * G.inPair k σ p
def outCo (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  (G.endFactor k σ (zeroArg p))⁻¹ * G.outPair k σ p

def readRow (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  (((G.endPair k σ p).2.comp (G.endScale p.2.2).inverse).comp (fstC g n)).comp
    (G.frameAt (gradeOrder k) p).inverse

def readCol (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  G.frameAt (gradeOrder k) p (insertAt n g 0 (G.endScale p.2.2 (G.endPair k σ p).1))

def inDiff (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  G.readRow k σ p - G.inPair k σ p • G.readRow k σ (zeroArg p)

def outDiff (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  G.readCol k σ p - G.outPair k σ p • G.readCol k σ (zeroArg p)

theorem EndGood.paired (h : G.EndGood k σ (ξ,0,x)) :
    G.inPair k σ (ξ,0,x) = 1 ∧ G.outPair k σ (ξ,0,x) = 1 :=
  ⟨(Good.selected h).1.1.2.2,(Good.selected h).1.1.2.2⟩

theorem EndGood.diffs (h : G.EndGood k σ (ξ,0,x)) :
    G.inDiff k σ (ξ,0,x) = 0 ∧ G.outDiff k σ (ξ,0,x) = 0 := by
  simp only [inDiff,outDiff,h.paired.1,h.paired.2,zeroArg,one_smul,sub_self,and_self]

theorem EndGood.coeffs (h : G.EndGood k σ (ξ,0,x)) :
    0 < G.inCo k σ (ξ,0,x) ∧ 0 < G.outCo k σ (ξ,0,x) := by
  simp only [inCo,outCo,h.paired.1,h.paired.2,zeroArg,mul_one]
  exact ⟨endFactor_pos h,inv_pos.mpr (endFactor_pos h)⟩

theorem row_formula (h : G.ends ξ x = G.normalizedEnd k σ (ξ,0,x)) :
    G.row ξ x = (G.endFactor k σ (ξ,0,x))⁻¹ • G.readRow k σ (ξ,0,x) := by
  simp only [row,h,normalizedEnd,readRow,frameAt_zero,ContinuousLinearMap.smul_comp]

theorem col_formula (h : G.ends ξ x = G.normalizedEnd k σ (ξ,0,x)) :
    G.column ξ x = G.endFactor k σ (ξ,0,x) • G.readCol k σ (ξ,0,x) := by
  simp only [column,h,normalizedEnd,readCol,frameAt_zero,map_smul]

theorem EndGood.inDiff (h : G.EndGood k σ (ξ,0,x))
    (he : G.ends ξ x = G.normalizedEnd k σ (ξ,0,x)) (e : ℝ) :
    G.inDiff k σ (ξ,e,x) = G.readRow k σ (ξ,e,x) - G.inCo k σ (ξ,e,x) • G.row ξ x := by
  rw [Graded.inDiff,inCo,row_formula he,smul_smul]
  simp only [zeroArg]
  rw [mul_comm (G.endFactor _ _ _),mul_assoc,mul_inv_cancel₀ (endFactor_pos h).ne',mul_one]

theorem EndGood.outDiff (h : G.EndGood k σ (ξ,0,x))
    (he : G.ends ξ x = G.normalizedEnd k σ (ξ,0,x)) (e : ℝ) :
    G.outDiff k σ (ξ,e,x) =
      G.readCol k σ (ξ,e,x) - G.outCo k σ (ξ,e,x) • G.column ξ x := by
  rw [Graded.outDiff,outCo,col_formula he,smul_smul]
  simp only [zeroArg]
  rw [mul_comm (G.endFactor _ _ _)⁻¹,mul_assoc,inv_mul_cancel₀ (endFactor_pos h).ne',mul_one]

theorem Short.in_factor (hs : G.Short k a b) (ha : 0 < S.α) (hx : x < G.c)
    (hg : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x))
    (he : G.ends S.ξ x = G.normalizedEnd k (sgn (x-G.c)) (S.ξ,0,x)) :
    (G.line k S (S.t G.c x)).l ((G.tailD S x).inverse (G.ends S.ξ x).r) =
      G.inCo k (sgn (x-G.c)) (S.ξ,S.e,x) := by
  rw [hs.left_tail ha hx,he,← pRow,(current_pair ha hx.ne hg).2]
  simp only [normalizedEnd,map_smul,(G.end_valid hx.ne).back,smul_eq_mul,inCo,zeroArg,inPair]

theorem Short.out_factor (hs : G.Short k a b) (ha : 0 < S.α) (hx : G.c < x)
    (hg : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x))
    (he : G.ends S.ξ x = G.normalizedEnd k (sgn (x-G.c)) (S.ξ,0,x)) :
    (G.ends S.ξ x).l (G.tailD S x (G.line k S (S.t G.c x)).r) / S.α^(k-1) =
      G.outCo k (sgn (x-G.c)) (S.ξ,S.e,x) := by
  rw [hs.right_tail ha hx,he,← pCol,(current_pair ha hx.ne' hg).1,smul_apply,map_smul,
    smul_eq_mul,mul_div_cancel_left₀ _ (pow_pos ha _).ne']
  simp only [normalizedEnd,smul_apply,ContinuousLinearMap.comp_apply,(G.end_valid hx.ne').back,
    smul_eq_mul,outCo,zeroArg,outPair]

def loadAt (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  G.outOf k S (G.tailD S x) (S.t G.c x)
def unloadAt (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  G.into k S (G.tailD S x) (S.t G.c x)

theorem Short.in_apply (hs : G.Short k a b) (ha : 0 < S.α) (hx : x < G.c)
    (hg : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x)) (y : Vec n) :
    G.modal k S (S.t G.c x) (G.loadAt k S x y) =
      G.readRow k (sgn (x-G.c)) (S.ξ,S.e,x) y := by
  rw [modal_eq,(current_pair ha hx.ne hg).2,loadAt,outOf,hs.left_tail ha hx,x_t ha,
    mul_apply_eq_comp,fst_lift hs.subdim]
  rfl

theorem Short.out_apply (hs : G.Short k a b) (ha : 0 < S.α) (hx : G.c < x)
    (hg : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x)) :
    G.unloadAt k S x (G.pureCol k S (S.t G.c x)) =
      S.α^(k-1) • G.readCol k (sgn (x-G.c)) (S.ξ,S.e,x) := by
  rw [pureCol,(current_pair ha hx.ne' hg).1,unloadAt,into,hs.right_tail ha hx,x_t ha,
    mul_apply_eq_comp,lift_apply,fst_insert hs.subdim,snd_upper hs.subdim,fuse,map_zero,
    add_zero,smul_apply,map_smul,map_smul]
  simp only [frame,readCol]

end Graded
end ReturnLaws
