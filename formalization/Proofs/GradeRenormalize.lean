module

public import Statement
public import Proofs.GradeBump
public import Proofs.PassageRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The signed test and the loss under the central rate change -/

theorem loss_shift {η : ℝ} (hη : 0 < η) (I D : ℝ) :
    loss η (Real.exp (-I/η)*D) = loss η D + (I : WithTop ℝ) := by
  by_cases hd : D = 0
  · simp [hd,loss]
  have hh := (Real.exp_pos (-I/η)).ne'
  rw [loss,loss,ite_eq_right (mul_ne_zero hh hd),ite_eq_right hd,abs_mul,
    abs_of_pos (Real.exp_pos _),Real.log_mul hh (abs_ne_zero.mpr hd),Real.log_exp,
    ← WithTop.coe_add,WithTop.coe_eq_coe]
  field_simp
  ring

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

theorem test_smul (G : Graded n g q) (ξ : Vec q) (u v c : ℝ) (A : Op n) :
    G.test ξ u v (c • A) = c * G.test ξ u v A := by
  rw [test,test,smul_apply,map_smul,smul_eq_mul]

theorem Vplus_eq (ha : 0 < S.α)
    (hi : IntervalIntegrable (G.rate (gradeOrder k) S) volume u v) (R C : ℝ) :
    G.Vplus k R C S v u =
      Real.exp (-(∫ t in S.t G.c u..S.t G.c v, bump g R C S.η t)/S.η) •
      G.V S (G.rate (gradeOrder k) S) v u := by
  rw [Vplus,V,V,rate_change _ _ (G.rate (gradeOrder k) S),← neg_sub,
    plus_integral ha hi,Scale.η,div_div_eq_mul_div]
  congr 2
  ring

theorem restore {I p : ℝ} (hh : p-z = α^2 * I) (o f d e : ℝ) :
    Real.exp ((o+p)/e) * (f*(Real.exp (-I/(e/α^2))*d)) = Real.exp ((o+z)/e) * (f*d) := by
  rw [mul_left_comm f,← mul_assoc,← Real.exp_add,div_div_eq_mul_div,← add_div]
  rw [show o+p+-I*α^2=o+z by linarith only [hh]]

theorem Short.reduced_cont (hs : G.Short k a b) (ζ L : ℝ) (J : ℕ) :
    ∀ᶠ S in G.scales k ζ L, ContinuousOn (G.rate J S) (Icc a b) := by
  obtain ⟨r,hr,hh⟩ := tube_args (P := fun p => ContDiffAt ℝ ∞ (G.reduced J) p)
    (fun x hx => hs.reduced_near hx J 0)
  filter_upwards [G.scale_ok k ζ L,(G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr),
    (G.scale_xi k ζ L).eventually (Metric.ball_mem_nhds _ hr)] with S hS he hξ
  intro x hx
  have hd := (hh _ hξ _ ⟨hS.eps.le,he.le⟩ _ hx).self_of_nhds
  exact ((absc_continuous G.dim_pos).continuousAt.comp
    (hd.continuousAt.comp (x := x) (f := fun y => (S.ξ,S.e,y)) (by fun_prop))).continuousWithinAt

theorem Ends.sub (he : G.Ends a b h u v) : Icc u v ⊆ Icc a b :=
  Icc_subset_Icc he.1.1 he.2.2

theorem Ends.lt (he : G.Ends a b h u v) (hh : 0 < h) : u < v := by
  linarith only [he.1.2,he.2.1,hh]


theorem Short.renormalize {G : Graded n g 0} (hs : G.Short k a b) (hh : 0 < h)
    (hr : ScaleRange k ζ L) (hR : 0 < R) (hC : 0 < C) (ht : 0 < tol) :
    G.Uniform k a b h ζ L (fun S u v => G.Renormalize k R C u v tol S) := by
  rw [uniform_iff]
  filter_upwards [hs.coord hr hh R, G.scale_ok k ζ L,
    (Short.eta G hr).eventually (allowance_small g hR hC ht),
    hs.reduced_cont ζ L (gradeOrder k)] with S hi hS ha hc u v he
  have hi' := (hc.mono he.sub).intervalIntegrable_of_Icc (μ := volume) (he.lt hh).le
  let I := ∫ t in S.t G.c u..S.t G.c v, bump g R C S.η t
  have heq := bump_integral g hR (hi u v he).1 (hi u v he).2 C S.η
  have hp := plus_integral hS.pos hi' R C
  have htest : G.test 0 u v (G.Vplus k R C S v u) =
      Real.exp (-I/S.η) * G.test 0 u v (G.V S (G.rate (gradeOrder k) S) v u) := by
    rw [Vplus_eq hS.pos hi',test_smul]
  refine ⟨heq,heq.symm ▸ ha.1,heq.symm ▸ ha.2.1,heq.symm ▸ ha.2.2,
    fun x _ => G.plus_sub k R C hS.pos x,hp,htest,?_,?_,?_⟩
  · rw [htest,mul_div_assoc,loss_shift hS.eta_pos]
  · intro hd
    simp [htest,hd,loss]
  intro o f
  rw [htest]
  exact restore hp _ _ _ _

end Graded
end ReturnLaws
