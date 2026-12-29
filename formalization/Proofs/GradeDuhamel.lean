module

public import Statement
public import Proofs.GradeInside

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Duhamel identity for the untruncated equation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
namespace Segment
variable (h : G.Segment k a b u v S)
include h

omit h in
theorem cancel_stable (A B W P : Op n) (η : ℝ) :
    (-1/η) • (P*A) * W + P * ((1/η) • ((B+A)*W)) =
      (1/η) • (P*B*W) := by
  rw [op_smul_mul,op_mul_smul,← mul_assoc,mul_add,add_mul,op_smul_add,neg_div,
    show -(1/η) • (P*A*W) = -((1/η) • (P*A*W)) from neg_smul (1/η) (P*A*W)]
  abel

theorem kernel_int (R₀ C₀ t : ℝ) {W : ℝ → Op n} (hw : ContinuousOn W (Icc u v)) :
    IntervalIntegrable (fun s => G.kernel S t s * G.centralB k R₀ C₀ S s * W s) volume u v := by
  refine ((h.variable_int R₀ C₀).continuousOn_mul (G.kernel_cont S t).continuousOn).mul_continuousOn ?_
  rwa [uIcc_of_le h.span]

theorem duhamel_end (R₀ C₀ : ℝ) :
    G.inside k R₀ C₀ S v u =
      G.kernel S v u + (1/S.η) • ∫ s in u..v,
        G.kernel S v s * G.centralB k R₀ C₀ S s * G.inside k R₀ C₀ S s u := by
  let W := fun t => G.inside k R₀ C₀ S t u
  let A := G.centralB k R₀ C₀ S
  have hw : ContinuousOn W (Icc u v) := h.inside_cont R₀ C₀
  have hk := (G.kernel_cont S v).continuousOn.mul hw
  have hi := (h.kernel_int R₀ C₀ v hw).smul (1/S.η)
  have hd : (∫ s in u..v, (1/S.η) • (G.kernel S v s * A s * W s)) =
      G.kernel S v v * W v - G.kernel S v u * W u := by
    refine integral_finite_jumps (f := fun t => G.kernel S v t * W t)
      {R₀,-R₀} h.span hk hi ?_
    intro s hs hn
    have hj : |s| ≠ R₀ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hn
      rw [abs_eq_max_neg]
      rcases le_total s (-s) with hh|hh
      · rw [max_eq_right hh]
        exact fun he => hn (Or.inr (by linarith only [he]))
      rw [max_eq_left hh]
      exact fun he => hn (Or.inl he)
    have he := (h.inside_deriv C₀ (Ioo_subset_Icc_self hs) hj).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    apply ((G.kernel_deriv S v s).fun_mul he).congr_deriv
    dsimp only [A,W]
    exact cancel_stable _ _ _ _ _
  rw [intervalIntegral.integral_smul,kernel_self,one_mul,show W u = 1 from h.inside_start _ _,
    mul_one] at hd
  exact (sub_eq_iff_eq_add'.mp hd.symm)

theorem duhamel (R₀ C₀ : ℝ) (ht : t ∈ Icc u v) :
    G.inside k R₀ C₀ S t u =
      G.kernel S t u + (1/S.η) • ∫ s in u..t,
        G.kernel S t s * G.centralB k R₀ C₀ S s * G.inside k R₀ C₀ S s u :=
  (h.sub (Icc_subset_Icc_right ht.2) ht.1).duhamel_end _ _

end Segment

def layer (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (u : ℝ)
    (Z : ℝ → Op n) (t : ℝ) :=
  (1/S.η) • ∫ s in u..t, G.kernel S t s * G.centralB k R₀ C₀ S s * Z s

variable {Z₁ Z₂ : ℝ → Op n}

namespace Segment
variable (h : G.Segment k a b u v S)
include h

theorem layer_cont (R₀ C₀ : ℝ) (hz : ContinuousOn Z₁ (Icc u v)) :
    ContinuousOn (G.layer k R₀ C₀ S u Z₁) (Icc u v) := by
  let F := fun s => G.kernel S u s * G.centralB k R₀ C₀ S s * Z₁ s
  have hi : IntervalIntegrable F volume u v := h.kernel_int R₀ C₀ u hz
  have hp := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
  rw [uIcc_of_le h.span] at hp
  apply (((G.kernel_fwd S u).continuousOn.mul hp).const_smul (1/S.η)).congr
  intro t ht
  have hi' := hi.mono_set (show uIcc u t ⊆ uIcc u v by
    rw [uIcc_of_le ht.1,uIcc_of_le h.span]; exact Icc_subset_Icc_right ht.2)
  have he := (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)
    (G.kernel S t u)).intervalIntegral_comp_comm hi'
  change (∫ s in u..t, G.kernel S t u * F s) = G.kernel S t u * ∫ s in u..t, F s at he
  change G.layer k R₀ C₀ S u Z₁ t = (1/S.η) • (G.kernel S t u * ∫ s in u..t, F s)
  rw [← he,layer]
  apply congrArg ((1/S.η) • ·)
  refine intervalIntegral.integral_congr ?_
  intro s _
  dsimp only [F]
  rw [← mul_assoc (G.kernel S t u),← mul_assoc (G.kernel S t u),kernel_chain]

theorem layer_sub (R₀ C₀ : ℝ) (hz : ContinuousOn Z₁ (Icc u v))
    (hw : ContinuousOn Z₂ (Icc u v)) (ht : t ∈ Icc u v) :
    G.layer k R₀ C₀ S u (fun s => Z₁ s-Z₂ s) t =
      G.layer k R₀ C₀ S u Z₁ t - G.layer k R₀ C₀ S u Z₂ t := by
  have hi : Icc u t ⊆ Icc u v := Icc_subset_Icc_right ht.2
  have hh := h.sub hi ht.1
  unfold layer
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hh.kernel_int R₀ C₀ t (hz.mono hi))
    (hh.kernel_int R₀ C₀ t (hw.mono hi)),op_smul_sub]

end Segment
end Graded
end ReturnLaws

