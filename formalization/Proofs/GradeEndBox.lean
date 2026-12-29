module

public import Statement
public import Proofs.GradeEndSmooth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform estimates on closed sets of regular physical sections -/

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

def endIn (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  G.inCo k (sgn (x-G.c)) (S.ξ,S.e,x)
def endOut (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  G.outCo k (sgn (x-G.c)) (S.ξ,S.e,x)

structure Endpoint (G : Graded n g q) (k : ℕ) (a b M : ℝ) (S : Scale q) (x : ℝ) : Prop where
  mem : x ∈ Icc a b
  ne : x ≠ G.c
  split : G.Split S.ξ x
  valid : G.EndLine S.ξ x (G.ends S.ξ x)
  fixed : G.ends S.ξ x = G.normalizedEnd k (sgn (x-G.c)) (S.ξ,0,x)
  good : G.EndGood k (sgn (x-G.c)) (S.ξ,S.e,x)
  left : 1/M ≤ G.endIn k S x ∧ G.endIn k S x ≤ M
  right : 1/M ≤ G.endOut k S x ∧ G.endOut k S x ≤ M
  frame : ‖G.frame k S x‖ ≤ M
  back : ‖(G.frame k S x).inverse‖ ≤ M
  diag : ‖G.endScale x‖ ≤ M
  undo : ‖(G.endScale x).inverse‖ ≤ M
  row : ‖G.row S.ξ x‖ ≤ M
  col : ‖G.column S.ξ x‖ ≤ M
  read_row : ‖G.readRow k (sgn (x-G.c)) (S.ξ,S.e,x)‖ ≤ M
  read_col : ‖G.readCol k (sgn (x-G.c)) (S.ξ,S.e,x)‖ ≤ M
  row_diff : ‖G.readRow k (sgn (x-G.c)) (S.ξ,S.e,x) -
    G.endIn k S x • G.row S.ξ x‖ ≤ M*S.e
  col_diff : ‖G.readCol k (sgn (x-G.c)) (S.ξ,S.e,x) -
    G.endOut k S x • G.column S.ξ x‖ ≤ M*S.e

theorem reciprocal_bounds (hm : 0 < M) (hx : 0 < x) (hh : ‖x‖ ≤ M) (hi : ‖x⁻¹‖ ≤ M) :
    1/M ≤ x ∧ x ≤ M := by
  rw [one_div,inv_le_iff_one_le_mul₀ hm,mul_comm,← inv_le_iff_one_le_mul₀ hx]
  exact ⟨(le_abs_self _).trans hi,(le_abs_self _).trans hh⟩

theorem section_ball (G : Graded n g q) (k : ℕ) (ζ L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ S in G.scales k ζ L, ∀ x : ℝ,
      (S.ξ,S.e,x) ∈ ball ((0:Vec q),(0:ℝ),x) δ ∧ (S.ξ,(0:ℝ),x) ∈ ball ((0:Vec q),(0:ℝ),x) δ := by
  filter_upwards [(G.scale_xi k ζ L).eventually (ball_mem_nhds _ hδ),
    (G.scale_e₀ k ζ L).eventually (ball_mem_nhds _ hδ)] with S hξ he x
  simp only [mem_ball,Prod.dist_eq,dist_self,max_lt_iff]
  exact ⟨⟨hξ,he,hδ⟩,hξ,hδ⟩

theorem vanishing_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Args q → E} (H : ∀ y ∈ ball ((0:Vec q),(0:ℝ),x) δ, ∀ z ∈ ball ((0:Vec q),(0:ℝ),x) δ,
      ‖F y-F z‖ ≤ M*‖y-z‖)
    (he : 0 < S.e) (h₁ : (S.ξ,S.e,x) ∈ ball ((0:Vec q),(0:ℝ),x) δ)
    (h₂ : (S.ξ,(0:ℝ),x) ∈ ball ((0:Vec q),(0:ℝ),x) δ) (hz : F (S.ξ,0,x) = 0) :
    ‖F (S.ξ,S.e,x)‖ ≤ M*S.e := by
  simpa only [hz,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
    Real.norm_eq_abs,abs_of_pos he,max_eq_left he.le,max_eq_right he.le] using H _ h₁ _ h₂

theorem section_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Graded n g q) (k : ℕ) (ζ L : ℝ) {F : Args q → E}
    (hh : ∀ x ∈ Icc u v, ContinuousAt F (0,0,x)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc u v, ‖F (S.ξ,S.e,x)‖ ≤ M := by
  have hc (p) (hp : p ∈ baseSet q u v) : ContinuousAt F p := by
    rcases p with ⟨ξ,e,x⟩
    obtain ⟨rfl,rfl,hx⟩ := hp
    exact hh _ hx
  filter_upwards [compact_sup (base_compact q u v) hc] with M hM
  obtain ⟨δ,hδ,hu⟩ := ((show Small fun δ => 0 < δ from self_mem_nhdsWithin).and hM).exists
  filter_upwards [G.section_ball k ζ L hδ] with S hS x hx
  exact hu (0,0,x) ⟨rfl,rfl,hx⟩ _ (hS x).1

theorem section_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Graded n g q) (k : ℕ) (ζ L : ℝ) {F : Args q → E}
    (hh : ∀ x ∈ Icc u v, ContDiffAt ℝ ∞ F (0,0,x)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc u v,
      F (S.ξ,0,x) = 0 → ‖F (S.ξ,S.e,x)‖ ≤ M*S.e := by
  have hc (p) (hp : p ∈ baseSet q u v) : ContDiffAt ℝ 1 F p := by
    rcases p with ⟨ξ,e,x⟩
    obtain ⟨rfl,rfl,hx⟩ := hp
    exact (hh _ hx).of_le (by simp)
  filter_upwards [compact_lipschitz (base_compact q u v) hc] with M hM
  obtain ⟨δ,hδ,hu⟩ := ((show Small fun δ => 0 < δ from self_mem_nhdsWithin).and hM).exists
  filter_upwards [G.section_ball k ζ L hδ,G.scale_ok k ζ L] with S hS ho x hx hz
  exact vanishing_estimate (hu (0,0,x) ⟨rfl,rfl,hx⟩) ho.eps (hS x).1 (hS x).2 hz

theorem edge_tests (ζ L : ℝ) (hh : ∀ x ∈ Icc u v, G.EndSmooth k σ x) :
    ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc u v, G.EndGood k σ (S.ξ,S.e,x) ∧
      0 < G.inCo k σ (S.ξ,S.e,x) ∧ 0 < G.outCo k σ (S.ξ,S.e,x) ∧
      G.EndGood k σ (S.ξ,0,x) := by
  have hc (p) (hp : p ∈ baseSet q u v) : ∀ᶠ y in 𝓝 p, G.EndGood k σ y ∧
      0 < G.inCo k σ y ∧ 0 < G.outCo k σ y := by
    rcases p with ⟨ξ,e,x⟩
    obtain ⟨rfl,rfl,hx⟩ := hp
    exact (hh _ hx).tests
  obtain ⟨δ,hδ,hu⟩ := ((show Small fun δ => 0 < δ from self_mem_nhdsWithin).and
    (near_compact (base_compact _ _ _) hc)).exists
  filter_upwards [G.section_ball k ζ L hδ] with S hS x hx
  have h := hu (0,0,x) ⟨rfl,rfl,hx⟩
  obtain ⟨hg,hi,ho⟩ := h _ (hS x).1
  exact ⟨hg,hi,ho,(h _ (hS x).2).1⟩

end Graded
end ReturnLaws
