module

public import Statement
public import Proofs.GradeEndScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The exact normalized endpoint tests on the order-zero slice -/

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

def endFactor (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  let d := G.orient σ (G.endPair k σ p)
  if σ < 0 then d⁻¹ else d

def normalizedEnd (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) : Line g :=
  let D := G.endScale p.2.2
  let z := G.endPair k σ p
  let c := G.endFactor k σ p
  ⟨c • D z.1,c⁻¹ • (z.2.comp D.inverse)⟩

def EndGood (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : Args q) :=
  Good (G.orient σ) (G.endModel k p) 0

theorem endFactor_pos (hg : G.EndGood k σ π₀) : 0 < G.endFactor k σ π₀ := by
  have hh : 0 < G.orient σ (G.endPair k σ π₀) := Good.selected hg |>.2
  simp only [endFactor]
  split_ifs <;> positivity

theorem EndLine.unique {z z' : Line g}
    (hz : G.EndLine ξ x z) (hz' : G.EndLine ξ x z') : z' = z := by
  obtain ⟨hA,h,h₁⟩ := hz
  obtain ⟨_,h',h₂⟩ := hz'
  have hv := h.rigid hA h'.1
  have hw := h.row_eq hA h'.2.1
  have he : z'.r = z.r := by
    by_cases hx : x < G.c
    · rw [ite_eq_left hx] at h₁ h₂
      have hc := congrArg (fun p : Vec g => p G.lo) hv
      simp only [h₂,PiLp.smul_apply,smul_eq_mul,h₁,mul_one] at hc
      rw [hv,← hc,one_smul]
    rw [ite_eq_right hx] at h₁ h₂
    have hc := DFunLike.congr_fun hw (axis G.hi)
    rw [h₂,smul_apply,h₁,smul_eq_mul,mul_one] at hc
    have hr : z'.l = z.l := by rw [hw,← hc,one_smul]
    rw [hv,← hr,h'.2.2,one_smul]
  have hh : z'.l = z.l := by
    rw [he] at h'
    exact h.unique hA h'
  cases z
  cases z'
  congr

theorem end_chart (G : Graded n g q) (k : ℕ) (ξ : Vec q) (hn : x ≠ G.c) :
    (G.endScale x).inverse * (groupBlock g (G.baseMat ξ x) - G.lc • 1) * G.endScale x =
      |x-G.c| • G.endModel k (ξ,0,x) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  simp only [endModel,reduced,star_zero,smul_smul,mul_one_div_cancel hp.ne',one_smul]

theorem EndGood.frozen (hg : G.EndGood k (sgn (x-G.c)) (ξ,0,x)) (hs : G.Split ξ x)
    (hd : g ≤ n) (hx : x ≠ G.c) :
    G.EndLine ξ x (G.normalizedEnd k (sgn (x-G.c)) (ξ,0,x)) := by
  have hh := G.end_chart k ξ hx
  have he := hg.1.of_chart (abs_pos.mpr (sub_ne_zero.mpr hx)) (G.end_valid hx) hh
  have hf := endFactor_pos hg
  have hp := ((Good.selected hg).1.1.of_chart (G.end_valid hx) hh).rescale hf.ne'
  rw [EndLine,hs.lam hd,he.absc_eq]
  refine ⟨he,hp,?_⟩
  have ht := (Good.selected hg).2
  rcases lt_or_gt_of_ne hx with h|h
  · simp only [normalizedEnd,endFactor,endPair,sgn,Real.sign_of_neg (sub_neg.mpr h),
      orient,ite_eq_left (by norm_num : (-1:ℝ) < 0),ite_eq_left h,PiLp.smul_apply,
      smul_eq_mul,end_left _ h,col_eq,coordinate_apply] at ht ⊢
    exact inv_mul_cancel₀ ht.ne'
  simp only [normalizedEnd,endFactor,endPair,sgn,Real.sign_of_pos (sub_pos.mpr h),
    orient,ite_eq_right (by norm_num : ¬ (1:ℝ) < 0),ite_eq_right h.not_gt,smul_apply,
    smul_eq_mul,ContinuousLinearMap.comp_apply,end_right _ h,row_eq] at ht ⊢
  exact inv_mul_cancel₀ ht.ne'

theorem EndGood.selected_end (hg : G.EndGood k (sgn (x-G.c)) (ξ,0,x)) (hs : G.Split ξ x)
    (hd : g ≤ n) (hx : x ≠ G.c) :
    G.EndLine ξ x (G.ends ξ x) ∧ G.ends ξ x = G.normalizedEnd k (sgn (x-G.c)) (ξ,0,x) := by
  have hh := hg.frozen hs hd hx
  have h := Classical.epsilon_spec (p := G.EndLine ξ x) ⟨_,hh⟩
  exact ⟨h,hh.unique h⟩

theorem EndLine.pairing (h : G.EndLine ξ x (G.ends ξ x)) (hs : G.Split ξ x)
    (hd : g ≤ n) : G.row ξ x (G.column ξ x) = 1 := by
  rw [row,column,ContinuousLinearMap.comp_apply,hs.2.1.back,ContinuousLinearMap.comp_apply]
  change (G.ends ξ x).l (fstC g n _) = _
  rw [fst_insert hd]
  exact h.2.1.2.2

theorem Ends.test_id (hl : G.EndLine ξ u (G.ends ξ u)) (hr : G.EndLine ξ v (G.ends ξ v))
    (hu : G.Split ξ u) (hv : G.Split ξ v) (hg : g ≤ n) :
    G.test ξ u v (G.Tstar ξ u v) = 1 := by
  rw [test,Tstar,outer,ContinuousLinearMap.smulRight_apply,hl.pairing hu hg,one_smul,
    hr.pairing hv hg]

theorem current_pair (ha : 0 < S.α) (hx : x ≠ G.c)
    (hg : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x)) :
    G.pCol k S (S.t G.c x) = (G.endPair k (sgn (x-G.c)) (S.ξ,S.e,x)).1 ∧
    G.pRow k S (S.t G.c x) = (G.endPair k (sgn (x-G.c)) (S.ξ,S.e,x)).2 := by
  have hh : Good (G.orient (sgn (S.t G.c x))) (G.H k S S.e (S.t G.c x)) 0 := by
    rw [G.end_h k S.e ha hx,time_sign ha hx]
    exact hg
  have he := line_eq (time_ne ha hx) hh
  rw [G.end_h k S.e ha hx,time_sign ha hx] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end Graded
end ReturnLaws
