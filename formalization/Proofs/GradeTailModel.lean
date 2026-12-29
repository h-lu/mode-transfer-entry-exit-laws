module

public import Statement
public import Proofs.GradeMiddle
public import Proofs.MovingFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Compact smooth charts for both tail eigenspaces and the two stable operators -/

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

abbrev TailArgs (g q k : ℕ) := Args q × ℝ × Coeff g k

def seeds (g q k : ℕ) (a b K : ℝ) : Set (TailArgs g q k) :=
  baseSet q a b ×ˢ {0} ×ˢ closedBall 0 K

theorem seeds_compact (g q k : ℕ) (a b K : ℝ) : IsCompact (seeds g q k a b K) :=
  (base_compact q a b).prod (isCompact_singleton.prod (isCompact_closedBall _ _))

def tailData (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : TailArgs g q k) : Data g q k :=
  (σ,σ*(p.1.2.2-G.c),p.1.2.2,p.1.1,p.1.2.1,G.attenuate p.2.1 p.2.2)

def tailModel (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : TailArgs g q k) :=
  G.model k (G.tailData k σ p)

def tailPair (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : TailArgs g q k) :=
  choose (G.orient σ) (G.tailModel k σ p)

def tailTop (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : TailArgs g q k) :=
  damp (G.tailModel k σ p) (absc (G.tailModel k σ p)) (G.tailPair k σ p).1 (G.tailPair k σ p).2

def tailBottom (G : Graded n g q) (k : ℕ) (σ : ℝ) (p : TailArgs g q k) :=
  G.lower (gradeOrder k) p.1 -
    (G.lc + σ*(p.1.2.2-G.c)*absc (G.tailModel k σ p)) • (1:Op (n-g))

theorem attenuate_zero (G : Graded n g q) (X : Coeff g k) :
    G.attenuate 0 X = 0 := by
  funext i j l
  by_cases he : l.val < G.count i j
  · simp [attenuate,he,zero_pow (by omega : G.count i j-l.val ≠ 0)]
  simp [attenuate,he]

theorem tail_data_smooth (G : Graded n g q) (k : ℕ) (σ : ℝ) :
    ContDiff ℝ ∞ (G.tailData k σ) := by
  have ha : ContDiff ℝ ∞ (fun p : TailArgs g q k => G.attenuate p.2.1 p.2.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    apply contDiff_pi.mpr
    intro l
    unfold attenuate
    split_ifs <;> fun_prop
  unfold tailData
  fun_prop

theorem Short.tail_base (hs : G.Short k a b) (hx : x ∈ Icc a b) (σ : ℝ) (X : Coeff g k) :
    G.tailModel k σ ((0,0,x),0,X) = G.limiting σ (σ*(x-G.c)) x := by
  simp only [tailModel,tailData,attenuate_zero,hs.model_base hx]

theorem Short.tail_good (hs : G.Short k a b) (hx : x ∈ Icc a b) (hσ : σ ∈ sides)
    (X : Coeff g k) : Good (G.orient σ) (G.tailModel k σ ((0,0,x),0,X)) 0 := by
  rw [hs.tail_base hx]
  rcases side_cases hσ with rfl|rfl
  · simpa only [orient,ite_eq_left (by norm_num : (-1:ℝ) < 0)] using
      (hs.left hx (-1*(x-G.c))).1
  simpa only [orient,ite_eq_right (by norm_num : ¬ (1:ℝ) < 0)] using
    (hs.right hx (1*(x-G.c))).1

theorem Short.group_shift (hs : G.Short k a b) (hx : x ∈ Icc a b) (hσ : σ ∈ sides) :
    cp (groupBlock g (G.baseMat 0 x) - G.lc • 1) =
      cp ((σ*(x-G.c)) • (σ • G.D₀ x)) := by
  have h := hs.shape hx
  rw [h.1,add_assoc,add_sub_cancel_left,smul_smul,
    show σ*(x-G.c)*σ = x-G.c by rcases side_cases hσ with rfl|rfl <;> ring]
  refine cp_triangular G.level (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [mat_add,Matrix.add_apply,(h.2 _ _).2.2 hij,add_zero]
  rw [mat_smul,Matrix.smul_apply,(h.2 _ _).1 hij.ne',smul_zero]


theorem Short.tail_root (hs : G.Short k a b) (hx : x ∈ Icc a b) (hσ : σ ∈ sides)
    (X : Coeff g k) :
    (cp (groupBlock g (G.baseMat 0 x))).eval
      ((G.lc + σ*(x-G.c)*absc (G.tailModel k σ ((0,0,x),0,X)) : ℝ) : ℂ) = 0 := by
  by_cases he : x = G.c
  · subst x
    simpa using hs.root_c
  have hn : σ*(x-G.c) ≠ 0 := mul_ne_zero
    (by rcases side_cases hσ with rfl|rfl <;> norm_num) (sub_ne_zero.mpr he)
  have hh := (hs.tail_good hx hσ X).1.root
  have hz : cp (G.tailModel k σ ((0,0,x),0,X)) = cp (σ • G.D₀ x) := by
    rw [hs.tail_base hx,limiting_cp (hs.shape hx)]
  rw [hz] at hh
  rw [Complex.ofReal_add,add_comm,← spectral_shift,hs.group_shift hx hσ,spectral_smul _ hn,
    Complex.ofReal_mul (σ*(x-G.c)),mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hn)]
  exact hh

theorem Short.tail_stable (hs : G.Short k a b) (hx : x ∈ Icc a b) (hσ : σ ∈ sides)
    (X : Coeff g k) :
    Below (G.tailTop k σ ((0,0,x),0,X)) 0 ∧ Below (G.tailBottom k σ ((0,0,x),0,X)) 0 := by
  have hg := hs.tail_good hx hσ X
  refine ⟨hg.1.damped hg.selected.1.1,?_⟩
  have hl := (hs.2 _ hx).2 _ (hs.tail_root hx hσ X)
  intro z hz
  simp only [tailBottom,lower,fullPoly_zero] at hz
  have hh := hl _ ((spectral_shift _ _ _).mp hz)
  rw [Complex.add_re,Complex.ofReal_re] at hh
  linarith only [hh]

theorem Short.tail_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (hσ : σ ∈ sides)
    (X : Coeff g k) :
    ContDiffAt ℝ ∞ (G.tailModel k σ) ((0,0,x),0,X) ∧
    ContDiffAt ℝ ∞ (G.tailPair k σ) ((0,0,x),0,X) ∧
    ContDiffAt ℝ ∞ (G.tailTop k σ) ((0,0,x),0,X) ∧
    ContDiffAt ℝ ∞ (G.tailBottom k σ) ((0,0,x),0,X) := by
  let p : TailArgs g q k := ((0,0,x),0,X)
  have hm : ContDiffAt ℝ ∞ (G.model k) (G.tailData k σ p) := by
    dsimp only [p,tailData]
    exact hs.model_smooth hx _ _ _
  have hd : ContDiffAt ℝ ∞ (G.tailModel k σ) p :=
    hm.comp p (G.tail_data_smooth k σ).contDiffAt
  have hg := hs.tail_good hx hσ X
  have hp : ContDiffAt ℝ ∞ (G.tailPair k σ) p := hg.local_choice.1.comp p hd
  have ha : ContDiffAt ℝ ∞ (fun y => absc (G.tailModel k σ y)) p := hg.1.smooth.comp p hd
  have hc := (hs.near hx (gradeOrder k)).self_of_nhds.2 (gradeOrder k) le_rfl
  have hl : ContDiffAt ℝ ∞ (fun y : TailArgs g q k => G.lower (gradeOrder k) y.1) p :=
    (hc.lower_smooth 0).comp p (f := Prod.fst) contDiffAt_fst
  refine ⟨hd,hp,(hd.sub (cd_outer hp.snd hp.fst)).sub (ha.smul contDiffAt_const),?_⟩
  have hh : ContDiffAt ℝ ∞ (fun y : TailArgs g q k =>
      G.lc + σ*(y.1.2.2-G.c)*absc (G.tailModel k σ y)) p :=
    contDiffAt_const.add ((contDiffAt_const.mul
      (contDiffAt_fst.snd.snd.sub contDiffAt_const)).mul ha)
  exact hl.sub (hh.smul contDiffAt_const)

end Graded
end ReturnLaws

