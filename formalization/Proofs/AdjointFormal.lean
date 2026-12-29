module

public import Statement
public import Proofs.AdjointBuild

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Existence, uniqueness and all-order cancellation for the formal adjoint gauge -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
variable {V : ℝ → Vec n} {W : ℝ → Row n}


structure Formal (B : ℝ → ℝ → Op n) (V : ℝ → Vec n) (W : ℝ → Row n) (D : DualSeries n)
    (I : Set ℝ) : Prop extends Chart B V W I where
  rows : ∀ j, SmoothNear (D.row j) I
  rates : ∀ j, SmoothNear (D.α j) I
  init : ∀ x ∈ I, D.row 0 x = W x ∧ D.α 0 x = speed B V W x
  gauge : ∀ j, 0 < j → ∀ x ∈ I, D.row j x (V x) = 0
  zero : ∀ j, ∀ x ∈ I, term B D j j x = 0

theorem Chart.construct (h : Chart B V W I) : Formal B V W (build B V W) I := by
  refine ⟨h,fun j => SmoothNear.of_eventually (fun _ hx =>
    (h.smooth_stage hx j).mono fun _ hr => hr.row _ le_rfl),
    fun j => SmoothNear.of_eventually (fun _ hx =>
      (h.smooth_stage hx j).mono fun _ hr => hr.scalar _ le_rfl),
    fun _ _ => ⟨rfl,rfl⟩,?_,?_⟩
  · rintro (_|j) hj x hx
    · omega
    rw [(build_step _ _ _ _).1]
    obtain ⟨hl,hv⟩ := h.spec x hx
    exact (correct_valid hl hv _).1
  rintro (_|j) x hx
  · rw [term,coeff_zero,residual_zero,sub_eq_zero]
    exact (h.spec x hx).2.1.2.1
  have hr := (h.smooth_stage hx (j+1)).self_of_nhds
  rw [step_term hr (h.regular x) le_rfl,ite_eq_left rfl,
    (build_step _ _ _ _).1,(build_step _ _ _ _).2]
  obtain ⟨hl,hv⟩ := h.spec x hx
  exact (correct_valid hl hv (term B (build B V W) j (j+1) x)).2

namespace Formal
variable (h : Formal B V W D I)
include h

theorem at_order (hx : x ∈ I) (k : ℕ) : Regular D k x :=
  ⟨fun _ _ => (h.rows _).at_point hx,fun _ _ => (h.rates _).at_point hx⟩

theorem cancel (hx : x ∈ I) (hi : i ≤ k) : term B D k i x = 0 :=
  (stable_term (h.at_order hx k) (h.regular x) hi).trans (h.zero _ _ hx)

theorem recurrence (hx : x ∈ I) (k : ℕ) :
    D.row (k+1) x = updateRow B V W D k x ∧ D.α (k+1) x = updateRate B V D k x := by
  obtain ⟨hl,hv⟩ := h.spec x hx
  have ht := h.zero (k+1) x hx
  rw [step_term (h.at_order hx _) (h.regular x) le_rfl,ite_eq_left rfl,
    (h.init x hx).1,(h.init x hx).2] at ht
  exact Equation.unique (z := term B D k (k+1) x)
    (u := D.row (k+1) x) (b := D.α (k+1) x) ⟨h.gauge _ (Nat.succ_pos k) x hx,ht⟩ hl hv

theorem restrict {J : Set ℝ} (hj : J ⊆ I) : Formal B V W D J :=
  ⟨⟨h.col.mono hj,h.row.mono hj,h.regular,fun _ hx => h.spec _ (hj hx)⟩,
    fun _ => (h.rows _).mono hj,fun _ => (h.rates _).mono hj,
    fun _ hx => h.init _ (hj hx),fun _ hi _ hx => h.gauge _ hi _ (hj hx),
    fun _ _ hx => h.zero _ _ (hj hx)⟩

theorem unique (h' : Formal B V W T I) (hu : UniqueDiffOn ℝ I) (k : ℕ) :
    Match D T k I := by
  induction k with
  | zero =>
    constructor <;> intro j hj <;> rw [Nat.eq_zero_of_le_zero hj] <;> intro x hx
    · exact (h.init _ hx).1.trans (h'.init _ hx).1.symm
    exact (h.init _ hx).2.trans (h'.init _ hx).2.symm
  | succ k ih =>
    have hh (x) (hx : x ∈ I) :=
      ih.term_eq hx hu (h.at_order hx _) (h'.at_order hx _) B (k+1)
    constructor
    · intro j hj
      rcases hj.eq_or_lt with rfl|hj
      · intro x hx
        rw [(h.recurrence hx k).1,(h'.recurrence hx k).1,updateRow,updateRow,hh x hx]
      exact ih.row _ (Nat.le_of_lt_succ hj)
    intro j hj
    rcases hj.eq_or_lt with rfl|hj
    · intro x hx
      rw [(h.recurrence hx k).2,(h'.recurrence hx k).2,updateRate,updateRate,hh x hx]
    exact ih.scalar _ (Nat.le_of_lt_succ hj)
end Formal

end Adjoint
end ReturnLaws
