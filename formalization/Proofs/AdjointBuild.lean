module

public import Statement
public import Proofs.AdjointUpdate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Order-by-order construction of the normalized formal row -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
variable {V : ℝ → Vec n} {W : ℝ → Row n}


def speed (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (x : ℝ) :=
  W x (B x 0 (V x))

def updateRow (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n)
    (D : DualSeries n) (k : ℕ) (x : ℝ) :=
  correct (B x 0) (speed B V W x) (V x) (W x) (term B D k (k+1) x)

def updateRate (B : ℝ → ℝ → Op n) (V : ℝ → Vec n)
    (D : DualSeries n) (k : ℕ) (x : ℝ) :=
  term B D k (k+1) x (V x)

def stage (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) : ℕ → DualSeries n
  | 0 => ⟨fun _ => W,fun _ => speed B V W⟩
  | k+1 =>
    let D := stage B V W k
    ⟨fun j => if j = k+1 then updateRow B V W D k else D.row j,
     fun j => if j = k+1 then updateRate B V D k else D.α j⟩

def build (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) : DualSeries n :=
  ⟨fun j => (stage B V W j).row j,fun j => (stage B V W j).α j⟩

theorem stage_agrees (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (hi : i ≤ k) :
    (stage B V W k).row i = (build B V W).row i ∧
    (stage B V W k).α i = (build B V W).α i := by
  induction k, hi using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ k hk ih =>
    simpa only [stage,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hk))] using ih

theorem prefix_term (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (k j : ℕ) :
    term B (stage B V W k) k j = term B (build B V W) k j := by
  have h : Match (stage B V W k) (build B V W) k univ :=
    ⟨fun i hi _ _ => congrFun (stage_agrees B V W hi).1 _,fun i hi _ _ => congrFun (stage_agrees B V W hi).2 _⟩
  have hr : poly (stage B V W k).row k = poly (build B V W).row k :=
    funext fun _ => funext fun e => poly_congr h.row (mem_univ _) e
  have ha : poly (stage B V W k).α k = poly (build B V W).α k :=
    funext fun _ => funext fun e => poly_congr h.scalar (mem_univ _) e
  funext x
  apply coeff_congr
  filter_upwards with e
  simp only [residual,change,hr,ha]

theorem build_zero (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) :
    (build B V W).row 0 = W ∧ (build B V W).α 0 = speed B V W :=
  ⟨rfl,rfl⟩

theorem build_step (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (k : ℕ) :
    (build B V W).row (k+1) = updateRow B V W (build B V W) k ∧
    (build B V W).α (k+1) = updateRate B V (build B V W) k := by
  change (stage B V W (k+1)).row (k+1) = _ ∧ (stage B V W (k+1)).α (k+1) = _
  constructor <;> funext x <;>
    simp only [stage,↓reduceIte,updateRow,updateRate,prefix_term]

structure Chart (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (I : Set ℝ) : Prop where
  col : SmoothNear V I
  row : SmoothNear W I
  regular : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry B) (x,0)
  spec : ∀ x ∈ I, Leader (B x 0) (speed B V W x) 0 ∧ UnitLine (B x 0) (speed B V W x) (V x) (W x)

namespace Chart
variable (h : Chart B V W I)
include h

theorem base_cd (x : ℝ) : ContDiffAt ℝ ∞ (fun y => B y 0) x :=
  (h.regular x).comp x (f := fun y => (y,0)) (by fun_prop)

theorem speed_smooth : SmoothNear (speed B V W) I := by
  apply SmoothNear.of_eventually
  intro x hx
  filter_upwards [h.col.eventually hx,h.row.eventually hx] with y hv hw
  exact hw.clm_apply ((h.base_cd y).clm_apply hv)

theorem nearby (hx : x ∈ I) :
    ∀ᶠ y in 𝓝 x, (damp (B y 0) (speed B V W y) (V y) (W y)).IsInvertible := by
  have hd : ContDiffAt ℝ ∞ (fun y => damp (B y 0) (speed B V W y) (V y) (W y)) x :=
    ((h.base_cd x).sub (cd_outer (h.row.at_point hx) (h.col.at_point hx))).sub
      ((h.speed_smooth.at_point hx).smul contDiffAt_const)
  obtain ⟨hl,hv⟩ := h.spec x hx
  exact hd.continuousAt.eventually (hl.damped hv.1).invertible.eventually_nhds

theorem smooth_stage (hx : x ∈ I) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, Regular (build B V W) k y := by
  induction k with
  | zero =>
    filter_upwards [h.row.eventually hx,h.speed_smooth.eventually hx] with y hw hs
    constructor <;> intro i hi <;> rw [Nat.eq_zero_of_le_zero hi]
    · exact hw
    exact hs
  | succ k ih =>
    filter_upwards [ih,h.col.eventually hx,h.row.eventually hx,h.speed_smooth.eventually hx,
      h.nearby hx] with y h₀ hv hw hs hd
    have ht := h₀.term_cd (h.regular y) (k+1)
    constructor
    · intro j hj
      rcases hj.eq_or_lt with rfl|hj
      · rw [(build_step _ _ _ _).1]
        exact correct_cd (h.base_cd y) hs hv hw ht hd
      exact h₀.row _ (Nat.le_of_lt_succ hj)
    intro j hj
    rcases hj.eq_or_lt with rfl|hj
    · rw [(build_step _ _ _ _).2]
      exact ht.clm_apply hv
    exact h₀.scalar _ (Nat.le_of_lt_succ hj)

end Chart

end Adjoint
end ReturnLaws
