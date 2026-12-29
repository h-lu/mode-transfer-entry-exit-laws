module

public import Statement
public import Proofs.GradeDivision
public import Proofs.GradeLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Jointly smooth remainders of the actual group polynomial -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def displacement (G : Graded n g q) (J : ℕ) (i j : Fin g) (z : (Vec q × ℝ) × ℝ) :=
  mat (G.star J z.1.1 z.1.2 z.2 - G.star J 0 0 z.2) i j

def residue (G : Graded n g q) (J : ℕ) (i j : Fin g) :=
  Taylor.rem G.c (G.displacement J i j) (G.count i j)

def RegularSegment (G : Graded n g q) (J : ℕ) (p : Vec q × ℝ) (x : ℝ) :=
  ∀ i j, Taylor.segment G.c (G.displacement J i j) p x

theorem Short.disturb (hs : G.Short k a b) (hx : x ∈ Icc a b) (J : ℕ) (i j : Fin g) :
    ∀ᶠ z in 𝓝 (((0:Vec q),(0:ℝ)),x), ContDiffAt ℝ ∞ (G.displacement J i j) z := by
  have h₁ : ContinuousAt (fun z : (Vec q × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) ((0,0),x) := by fun_prop
  have h₂ : ContinuousAt (fun z : (Vec q × ℝ) × ℝ => ((0:Vec q),(0:ℝ),z.2)) ((0,0),x) := by
    fun_prop
  filter_upwards [h₁.eventually (hs.reduced_near hx J 0),
    h₂.eventually (hs.reduced_near hx J 0)] with z h₃ h₄
  have hf := h₃.comp z (f := fun z : (Vec q × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) (by fun_prop)
  have hg := h₄.comp z (f := fun z : (Vec q × ℝ) × ℝ => ((0:Vec q),(0:ℝ),z.2)) (by fun_prop)
  exact (matrixEntry_smooth i j).contDiffAt.comp z (hf.sub hg)

theorem Short.segments (hs : G.Short k a b) (J : ℕ) :
    ∀ᶠ p in 𝓝 ((0:Vec q),(0:ℝ)), ∀ x ∈ Icc a b, G.RegularSegment J p x := by
  have hu : ∀ᶠ p in 𝓝 ((0:Vec q),(0:ℝ)), ∀ i j, ∀ y ∈ Icc a b,
      ContDiffAt ℝ ∞ (G.displacement J i j) (p,y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually (fun y hy => hs.disturb hy J i j)
  filter_upwards [hu] with p hp x hx i j y hy
  exact hp i j y (uIcc_subset_Icc (Ioo_subset_Icc_self hs.center) hx hy)

theorem RegularSegment.smooth (hh : G.RegularSegment J (ξ,e) x) (i j : Fin g) :
    ContDiffAt ℝ ∞ (G.residue J i j) ((ξ,e),x) :=
  (hh i j).rem_smooth _


theorem Short.residue_zero (hs : G.Short k a b) (hx : x ∈ Icc a b) (J : ℕ) (i j : Fin g) :
    G.residue J i j ((0,0),x) = 0 :=
  Taylor.rem_zero (f := G.displacement J i j) (p := (0,0)) (by simp [displacement])
    _ _ _ ((hs.segments J).self_of_nhds x hx i j)

theorem RegularSegment.expand (hh : G.RegularSegment J (ξ,e) x) (i j : Fin g) :
    mat (G.star J ξ e x - G.star J 0 0 x) i j =
      (∑ l ∈ Finset.range (G.count i j), (x-G.c)^l * G.perturb J ξ e i j l) +
        (x-G.c)^(G.count i j) * G.residue J i j ((ξ,e),x) :=
  (hh i j).expand _

theorem Short.both_segments (hs : G.Short k a b) (ζ L : ℝ) (J : ℕ) :
    ∀ᶠ S in G.scales k ζ L, ∀ e' ∈ ({0,S.e} : Set ℝ), ∀ x ∈ Icc a b,
      G.RegularSegment J (S.ξ,e') x := by
  have hξ := G.scale_xi k ζ L
  have hh := hs.segments J
  filter_upwards [(hξ.prodMk_nhds (G.scale_e₀ k ζ L)).eventually hh,
    (hξ.prodMk_nhds tendsto_const_nhds).eventually hh] with S he h₀ e' he'
  rcases (show e' = 0 ∨ e' = S.e by simpa using he') with rfl|rfl
  · exact h₀
  exact he

end Graded
end ReturnLaws
