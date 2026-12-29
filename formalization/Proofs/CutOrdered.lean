module

public import Statement
public import Proofs.CutTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Evaluation of the noncommutative ordered map on the initial eigenvector -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}



def stageMap (P : Passage n d m) (δ : ℝ) (T : Fin m → ℝ) (p : ℝ × Op n) (j : Fin m) :=
  let across := T j • outer (P.r (P.right j)) (P.l (P.left j))
  (P.right j, across * P.regularMap δ (P.left j) p.1 * p.2)

def stages (P : Passage n d m) (δ : ℝ) (T : Fin m → ℝ) (x s : ℝ)
    (A : Op n) (l : List (Fin m)) :=
  let p := l.foldl (P.stageMap δ T) (s,A)
  P.regularMap δ x p.1 * p.2

theorem stages_step (P : Passage n d m) (δ : ℝ) (T : Fin m → ℝ) (x s : ℝ)
    (A : Op n) (j : Fin m) (l : List (Fin m)) :
    P.stages δ T x s A (j::l) =
      P.stages δ T x (P.right j) (P.stageMap δ T (s,A) j).2 l := rfl

theorem EntrySide.stage_line (h : P.EntrySide γ) (hs : s ∈ P.regularSet)
    (ha : A v = E • P.r s) (δ : ℝ) (T : Fin m → ℝ) (j : Fin m) :
    (P.stageMap δ T (s,A) j).2 v = (E * P.scalar δ (P.left j) s * T j) • P.r (P.right j) := by
  change T j • P.l (P.left j) (P.regularMap δ (P.left j) s (A v)) • P.r (P.right j) = _
  rw [ha,map_smul,h.regular_line hs,map_smul,map_smul,
    (h.spectral (h.left j)).2.1.2.2,smul_eq_mul,smul_eq_mul,mul_one,smul_smul,mul_comm]

theorem Itinerary.evaluate (hl : P.Itinerary x s l) (h : P.EntrySide γ)
    (hi : Integrable (P.unmixed δ)) (ha : A v = E • P.r s) (T : Fin m → ℝ) :
    P.stages δ T x s A l v = (E * P.along δ x s * (l.map T).prod) • P.r x := by
  induction hl generalizing A E with
  | @last s hlt hs =>
    change P.regularMap δ x s (A v) = _
    rw [ha,map_smul,h.regular_line (hs (left_mem_Icc.mpr hlt.le)),smul_smul,
      along_regular hlt.le hs,List.map_nil,List.prod_nil,mul_one]
  | @step s j l hlt hs _ ih =>
    rw [stages_step,ih (h.stage_line (hs (left_mem_Icc.mpr hlt.le)) ha δ T j),
      h.along_step hi hlt.le hs,List.map_cons,List.prod_cons]
    congr 1
    ring

theorem EntrySide.matrix_product (h : P.EntrySide γ) (hi : Integrable (P.unmixed δ))
    (hx : x ∈ Icc P.u P.v) (T : Fin m → ℝ) (E : ℝ) :
    P.product δ E T x = E * P.l x (P.orderedMap δ T x (P.r P.a)) := by
  have hp : P.orderedMap δ T x (P.r P.a) =
      (1 * P.along δ x P.a * ((indices m).map T).prod) • P.r x :=
    (h.complete hx).evaluate h hi (A := 1) (v := P.r P.a) (by simp) T
  rw [h.product_eq hi hx,hp,indices_prod,map_smul,(h.spectral (h.finish hx)).2.1.2.2,
    smul_eq_mul]
  ring

end Passage
end ReturnLaws
