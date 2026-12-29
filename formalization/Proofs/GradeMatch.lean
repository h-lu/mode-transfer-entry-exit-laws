module

public import Statement
public import Proofs.GradeConjugate
public import Proofs.GradeChange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact identification of the compact parameterization in each chart -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

theorem Shape.model_rescale (hx : G.Shape x) (hr : 0 < r) (t w : ℝ) (ξ : Vec q)
    (e : ℝ) (X : Coeff g k) (i j : Fin g) :
    G.entryScale r i j * mat (G.model k (r*t,w,x,ξ,e,X)) i j =
      mat (G.model k (t,w*r,x,ξ,e,G.attenuate r⁻¹ X)) i j := by
  rw [model_entry,model_entry,mul_add,mul_add,hx.scale_diag hr,G.scale_upper,mul_add,
    scale_packet _ hr,scale_residue _ hr]

theorem Shape.outer_model (hx : G.Shape x) (ht : t ≠ 0) (w : ℝ) (ξ : Vec q)
    (e : ℝ) (X : Coeff g k) :
    (1/|t|) • ((G.outerD t).inverse * G.model k (t,w,x,ξ,e,X) * G.outerD t) =
      G.model k (sgn t,w*|t|,x,ξ,e,G.attenuate |t|⁻¹ X) := by
  apply mat_injective
  ext i j
  rw [outer_entry G ht]
  have he := hx.model_rescale (abs_pos.mpr ht) (sgn t) w ξ e X i j
  rwa [mul_comm |t|,sgn_mul_abs] at he

theorem Short.scale_sum (hs : G.Short k a b) (ha : 0 < S.α) (e t : ℝ) (i j : Fin g) :
    G.entryScale S.α i j * (∑ l ∈ Finset.range (G.count i j),
      (S.α*t)^l * G.perturb (gradeOrder k) S.ξ e i j l) =
      G.packet (G.coeffs k S e) t i j := by
  rw [hs.packet_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hu := Finset.mem_range.mp hl
  rw [entryScale_lower _ _ _ _ (lt_of_le_of_lt (Nat.zero_le l) hu),monomial,
    mul_pow,pow_sub₀ S.α ha.ne' hu.le]
  field_simp

theorem RegularSegment.scale (hh : G.RegularSegment (gradeOrder k) (S.ξ,e) (S.x G.c t))
    (hs : G.Short k a b) (ha : 0 < S.α) (i j : Fin g) :
    G.entryScale S.α i j * mat (G.star (gradeOrder k) S.ξ e (S.x G.c t) -
      G.star (gradeOrder k) 0 0 (S.x G.c t)) i j =
    G.packet (G.coeffs k S e) t i j + S.α^G.excess i j * t^G.count i j *
      G.residue (gradeOrder k) i j ((S.ξ,e),S.x G.c t) := by
  rw [hh.expand,show S.x G.c t - G.c = S.α*t by simp [Scale.x],mul_add,hs.scale_sum ha]
  have he := G.scale_residue ha 1 t
    (G.residue (gradeOrder k) i j ((S.ξ,e),S.x G.c t)) i j
  rw [one_pow,one_mul,one_mul] at he
  rw [he]


theorem Short.F_model (hs : G.Short k a b) (ha : 0 < S.α)
    (hx : S.x G.c t ∈ Icc a b) (hh : G.RegularSegment (gradeOrder k) (S.ξ,e) (S.x G.c t)) :
    G.F (gradeOrder k) S e t =
      G.model k (t,S.α,S.x G.c t,S.ξ,e,G.coeffs k S e) := by
  let x := S.x G.c t
  have h₀ := hs.shape hx
  have he : G.star (gradeOrder k) S.ξ e x - G.lc • 1 =
      (S.α*t) • G.D₀ x + G.U x +
      (G.star (gradeOrder k) S.ξ e x - G.star (gradeOrder k) 0 0 x) := by
    rw [star_zero,h₀.1,show x-G.c = S.α*t by simp [x,Scale.x]]
    abel
  apply mat_injective
  ext i j
  unfold F
  rw [weighted_entry G ha,he,mat_add,Matrix.add_apply,mul_add,mat_add,Matrix.add_apply,
    mat_smul,Matrix.smul_apply,smul_eq_mul,mul_add,h₀.scale_diag ha,h₀.scale_upper,
    hh.scale hs ha,model_entry]

theorem Short.H_model (hs : G.Short k a b) (ha : 0 < S.α) (ht : t ≠ 0)
    (hx : S.x G.c t ∈ Icc a b) (hh : G.RegularSegment (gradeOrder k) (S.ξ,e) (S.x G.c t)) :
    G.H k S e t =
      G.model k (sgn t,S.α*|t|,S.x G.c t,S.ξ,e,G.attenuate |t|⁻¹ (G.coeffs k S e)) := by
  rw [H,hs.F_model ha hx hh,(hs.shape hx).outer_model ht]

theorem Short.frozen_tail (hs : G.Short k a b) (ht : t ≠ 0) (X : Coeff g k) :
    absc (G.model k (sgn t,0,G.c,0,0,G.attenuate |t|⁻¹ X)) =
      absc (G.model k (t,0,G.c,0,0,X))/|t| := by
  have he := (hs.shape (Ioo_subset_Icc_self hs.center)).outer_model ht 0 0 0 X
  rw [zero_mul] at he
  rw [← he,absc_scale G.dim_pos _ (one_div_pos.mpr (abs_pos.mpr ht)),(G.outer_valid ht).absc,
    one_div,inv_mul_eq_div]

end Graded
end ReturnLaws
