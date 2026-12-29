module

public import Statement
public import Proofs.CarryPieces

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Propagation along the complete ordered sequence of gaps and cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}

variable {μ B G : ℝ} {p q' : Vec n}
structure Prepared (P : Passage n d m) (X : ℝ → ℝ) (δ e γ ξ η L : ℝ) : Prop where
  small : e ∈ Ioc 0 1
  decay : 0 < ξ
  spend : 0 < η
  side : P.EntrySide γ
  integrable : Integrable (P.unmixed δ)
  chain : ∀ {s a b}, s ∈ Icc P.a P.v → a ∈ Icc P.a P.v → b ∈ Icc P.a P.v →
    ∀ v : Vec n, P.V X δ e b s v = P.V X δ e b a (P.V X δ e a s v)
  gap : ∀ {a b}, a ≤ b → Icc a b ⊆ P.regularSet →
    Transfer e ξ η L (P.scalar δ b a) (P.V X δ e b a) (P.r a) (P.r b)
  cut : ∀ j, Transfer e ξ η L (P.factor X δ e j)
    (P.V X δ e (P.right j) (P.left j)) (P.r (P.left j)) (P.r (P.right j))

namespace Prepared
open Approx
variable (h : P.Prepared X δ e γ ξ η L)

def total (L : ℝ) : ℕ → ℝ → ℝ
  | 0, C => advance C L
  | k+1, C => total L k (advance (advance C L) L)

theorem total_pos (hl : 0 < L) (hc : 0 < C) (k : ℕ) : 0 < total L k C := by
  induction k generalizing C with
  | zero => exact advance_pos hc hl
  | succ k ih => exact ih (advance_pos (advance_pos hc hl) hl)

def count (k : ℕ) : ℝ := 2*k+1

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; positivity

include h

theorem deliver (hx : x ∈ Icc P.u P.v) (hs : P.Itinerary x s l)
    (ha : Approx e ξ μ C E v (P.r s)) :
    Approx e ξ (μ + count l.length * η) (total L l.length C)
      (E * P.along δ x s * (l.map (P.factor X δ e)).prod)
      (P.V X δ e x s v) (P.r x) := by
  have hp := h.side
  induction hs generalizing μ C E v with
  | last hlt hr =>
    rw [along_regular hlt.le hr,List.map_nil,List.prod_nil,mul_one,List.length_nil,
      show count 0 = 1 by simp [count],one_mul]
    exact ha.step (h.gap hlt.le hr) h.small h.decay h.spend
  | @step s j l hlt hr _ ih =>
    have h₁ := ha.step (h.gap hlt.le hr) h.small h.decay h.spend
    have h₂ := h₁.step (h.cut j) h.small h.decay h.spend
    have hz := ih h₂
    have hx' := (hp.finish hx).1
    have hs' := (hr (left_mem_Icc.mpr hlt.le)).1
    have hl := (hp.left j).1
    have hb := (hp.right j).1
    rw [h.chain hs' hb hx',h.chain hs' hl hb,hp.along_step h.integrable hlt.le hr,
      List.map_cons,List.prod_cons,List.length_cons,total,
      show μ + count (l.length+1)*η = μ+η+η + count l.length*η by
        unfold count; push_cast; ring]
    convert hz using 1
    ring

theorem signed (hx : x ∈ Icc P.u P.v) (hs : s ∈ Ico P.a P.u)
    (hr : Icc P.a s ⊆ P.regularSet) (hw : ∀ j, s < P.left j)
    (ha : Approx e ξ 0 C (E * P.scalar δ s P.a) v (P.r s)) :
    Approx e ξ (count m * η) (total L m C) (P.K X δ e E x) (P.V X δ e x s v) (P.r x) := by
  have hh := h.deliver hx (h.side.itinerary hx hs hw) ha
  rw [show (indices m).length = m by simp [indices],zero_add,indices_prod,
    ← along_regular hs.1 hr,mul_assoc E,along_chain h.integrable] at hh
  rw [K,h.side.product_eq h.integrable hx]
  exact hh

end Prepared

open Arc in
theorem LinearStage.prepare {N : ℝ} (h : P.LinearStage X δ e M N)
    (hp : P.EntrySide γ) (hv : P.Rate e η) (hd : P.LinearData X δ e C ξ)
    (hc : 0 < C) (hx : 0 < ξ) (hη : 0 < η)
    (hu : OnPairs P.a P.v fun s t => ‖P.V X δ e t s‖ ≤ Real.exp (η/e))
    (h₀ : maxCarry M ≤ L) (h₁ : LinearStage.bound M * maxCarry M ≤ L)
    (h₂ : C * maxCarry M ≤ L) (h₃ : C+M ≤ L) :
    P.Prepared X δ e γ ξ η L := by
  refine ⟨h.data.small,hx,hη,hp,hp.unmixed_integrable h.data.corr,?_,
    Transfer.regular hp h hv hd hc hη h₀ h₁ h₂,Transfer.across hp h hd hc h₃ hu⟩
  intro s a b hs ha hb v
  exact congrArg (fun A : Op n => A v)
    (rate_chain h.data.flow hv.ordered hv.integrable hb ha hs).symm

end Passage
end ReturnLaws
