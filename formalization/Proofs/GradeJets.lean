module

public import Statement
public import Proofs.Valid
public import Proofs.Scalar
public import Proofs.Abscissa

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth dependence of the actual reduced polynomial and its spatial jets -/

theorem matrixEntry_smooth {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ∞ (fun A : Op n => mat A i j) := by
  have he : (fun A : Op n => mat A i j) = fun A => coordinate i (A (axis j)) :=
    funext fun A => mat_entry A i j
  rw [he]
  fun_prop

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

theorem dim_pos (G : Graded n g q) : 0 < g := G.lo.pos

theorem Short.center (hs : G.Short k a b) : G.c ∈ Ioo a b := hs.1.2.2.1
theorem Short.subdim (hs : G.Short k a b) : g ≤ n := hs.1.2.1
theorem Short.shape (hs : G.Short k a b) (hx : x ∈ Icc a b) : G.Shape x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hs.1
  exact h _ hx

theorem Short.level (hs : G.Short k a b) (i : Fin g) : G.level i < k := by
  obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := hs.1
  exact hl i

theorem Short.count_le (hs : G.Short k a b) (i j : Fin g) : G.count i j ≤ k := by
  have hi := hs.level i
  unfold count
  omega

def jet (G : Graded n g q) (J i : ℕ) (p : Vec q × ℝ) :=
  term g (G.A p.1) (G.R p.1) J i p.2

theorem Regular.jet_smooth (hr : G.Regular J (ξ,0,x)) (i : ℕ) :
    ContDiffAt ℝ ∞ (G.jet J i) (ξ,x) := by
  let W := fun u : Vec q × ℝ => fun t => G.transformed J (u.1,t,u.2)
  have hw : ContDiffAt ℝ ∞ (Function.uncurry W) ((ξ,x),0) :=
    hr.full_smooth.comp ((ξ,x),0) (f := fun z : (Vec q × ℝ) × ℝ => (z.1.1,z.2,z.1.2))
      (by fun_prop)
  exact (contDiffAt_const.clm_comp (coeff_smooth hw i)).clm_comp contDiffAt_const

def reduced (G : Graded n g q) (J : ℕ) (p : Args q) := G.star J p.1 p.2.1 p.2.2

theorem Regular.reduced_smooth (hr : G.Regular J (ξ,0,x)) (e : ℝ) :
    ContDiffAt ℝ ∞ (G.reduced J) (ξ,e,x) := by
  unfold reduced star polynomial trunc
  apply ContDiffAt.sum
  intro i _
  exact ((contDiffAt_snd.fst : ContDiffAt ℝ ∞ (fun p : Args q => p.2.1) (ξ,e,x)).pow i).smul ((hr.jet_smooth i).comp (ξ,e,x)
    (f := fun p : Args q => (p.1,p.2.2)) (by fun_prop))

theorem Short.reduced_near (hs : G.Short k a b) (hx : x ∈ Icc a b) (J : ℕ) (e : ℝ) :
    ∀ᶠ p in 𝓝 ((0:Vec q),e,x), ContDiffAt ℝ ∞ (G.reduced J) p := by
  have hf : ContinuousAt (fun p : Args q => (p.1,(0:ℝ),p.2.2)) (0,e,x) := by fun_prop
  filter_upwards [hf.eventually (hs.near hx J)] with p hp
  exact (hp.2 J le_rfl).reduced_smooth p.2.1

theorem star_zero (G : Graded n g q) (J : ℕ) (ξ : Vec q) (x : ℝ) :
    G.star J ξ 0 x = groupBlock g (G.baseMat ξ x) := by
  rw [star,polynomial,trunc,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [pow_zero,one_smul,term,coeff_zero]
    exact congrArg (groupBlock g) (G.transformed_zero J ξ x)
  intro i _ hi
  rw [zero_pow hi,op_zero_smul]

theorem perturb_zero (G : Graded n g q) (J : ℕ) (i j : Fin g) (l : ℕ) :
    G.perturb J 0 0 i j l = 0 := by
  simp [perturb]

theorem Short.perturb_smooth (hs : G.Short k a b) (J : ℕ) (i j : Fin g) (l : ℕ) :
    ∀ᶠ p in 𝓝 ((0:Vec q),(0:ℝ)),
      ContDiffAt ℝ ∞ (fun z => G.perturb J z.1 z.2 i j l) p := by
  have hf : ContinuousAt (fun z : Vec q × ℝ => (z.1,z.2,G.c)) (0,0) := by fun_prop
  have hx := Ioo_subset_Icc_self hs.center
  have hh := hs.reduced_near hx J 0
  filter_upwards [hf.eventually hh] with p hp
  let f := fun z : Vec q × ℝ => fun x => mat (G.star J z.1 z.2 x - G.star J 0 0 x) i j
  have hd : ContDiffAt ℝ ∞ (Function.uncurry f) (p,G.c) :=
    (matrixEntry_smooth i j).contDiffAt.comp _ (f := fun z : (Vec q × ℝ) × ℝ =>
      G.star J z.1.1 z.1.2 z.2 - G.star J 0 0 z.2)
      ((hp.comp (p,G.c) (f := fun z => (z.1.1,z.1.2,z.2)) (by fun_prop)).sub
        (hh.self_of_nhds.comp (p,G.c) (f := fun z => (0,0,z.2)) (by fun_prop)))
  exact (partial_iterated (g := fun _ => G.c) hd contDiffAt_const l).div_const _


end Graded
end ReturnLaws
