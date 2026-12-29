module

public import Statement
public import Proofs.GradeFar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two tail bounds in the action comparison -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem Far.polynomial (hf : G.Far k a b δ γ M) (hs : G.Short k a b)
    (hδ : 0 < δ) (hM : 1 ≤ M) (hu : Reach k L δ R)
    (hX : ‖X‖ ≤ L^k) (hY : ‖Y‖ ≤ L^k) (ht : R ≤ |t|) :
    |absc (G.model k (t,0,G.c,0,0,G.partialChange X Y)) -
      absc (G.model k (t,0,G.c,0,0,X))| ≤ M*(L^k+L^k) / |t|^2 := by
  have ht' := hu.ne ht
  have hp := hu.pos.trans_le ht
  have hx := Ioo_subset_Icc_self hs.center
  have hw : (0:ℝ) ∈ Icc 0 (b-a) := ⟨le_rfl,sub_nonneg.mpr (hs.center.1.trans hs.center.2).le⟩
  have hd := farSet_mem g q k (side_mem ht') hw hx
  have hb (Z : Coeff g k) (hZ : ‖Z‖ ≤ L^k) :
      (sgn t,(0:ℝ),G.c,(0:Vec q),(0:ℝ),G.attenuate |t|⁻¹ Z) ∈ ball (sgn t,(0:ℝ),G.c,0,0,0) δ :=
    far_ball hδ (by simpa) (by simpa) (hu.attenuated hδ ht _ hZ)
  have hh := (hf _ hd _ (hb _ (partial_norm hX hY G))).2 _ (hb _ hX)
  rw [hs.frozen_tail ht',hs.frozen_tail ht',← sub_div,abs_div,abs_of_pos hp,data_diff,abs_zero,
    max_eq_right (norm_nonneg _)] at hh
  have h' := (G.partial_decay (hu.inv ht) X Y).trans
    (mul_le_mul_of_nonneg_left (add_le_add hY hX) (by positivity))
  apply ((div_le_iff₀ hp).mp (hh.trans (mul_le_mul_of_nonneg_left h' (zero_le_one.trans hM)))).trans
  exact le_of_eq (by field_simp)

theorem Far.density (hf : G.Far k a b δ γ M) (hs : G.Short k a b)
    (hδ : 0 < δ) (hM : 1 ≤ M) (hu : Reach k L δ R) (hr : ScaleRange k ζ L)
    (hS : G.ScaleOK k ζ L S) (ht : R ≤ |t|) :
    |G.density k S t| ≤ M*(L^k+L^k) / |t|^2 := by
  rw [Graded.density,hs.p_one,hs.p_zero]
  exact hf.polynomial hs hδ hM hu (hs.coeff_bound hr hS (by simp))
    (hs.coeff_bound hr hS (by simp)) ht


theorem ScaleOK.eps_tail (hS : G.ScaleOK k ζ L S) (ht : 0 < |t|) (hd : S.α * |t| ≤ D) :
    S.e ≤ D^2 * S.η * (|t|⁻¹)^2 := by
  have hh := le_mul_inv_iff₀ ht |>.mpr hd
  have hp := hS.pos
  have he := hS.eps
  have hl := pow_le_pow_left₀ hp.le hh 2
  rw [Scale.η]
  field_simp
  rw [mul_pow,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hl
  exact hl

theorem Jump.data (hj : G.Jump k S C) (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hS : G.ScaleOK k ζ L S) (hC : 0 ≤ C)
    (hu : Reach k L δ R) (ht : R ≤ |t|) (hD : 1 ≤ D) (hd : S.α * |t| ≤ D)
    (σ w x : ℝ) :
    ‖((σ,w,x,S.ξ,S.e,G.attenuate |t|⁻¹ (G.coeffs k S S.e)) : Data g q k) -
      (σ,w,x,S.ξ,0,G.attenuate |t|⁻¹ (G.coeffs k S 0))‖ ≤
      (D^2+C*D)*S.η*(|t|⁻¹)^2 + (|t|⁻¹)^3 * (L^k+L^k) := by
  have hp := hu.pos.trans_le ht
  have he := hS.eta_pos
  have hL := hr.mult
  rw [data_diff,abs_of_pos hS.eps,add_mul,add_mul,add_assoc]
  refine max_le ?_ ?_
  · exact (hS.eps_tail hp hd).trans (le_add_of_nonneg_right (by positivity))
  exact (hj.total hs hr hS hC hD (hu.inv ht) ((le_mul_inv_iff₀ hp).mpr hd)).trans
    (le_add_of_nonneg_left (by positivity))

theorem Far.current (hf : G.Far k a b δ γ M) (hs : G.Short k a b)
    (hr : ScaleRange k ζ L) (hu : Reach k L δ R) (hb : G.InBox k a b ζ L δ S)
    (hM : 1 ≤ M) (hj : G.Jump k S C) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hD' : b-a ≤ D)
    (ht : R ≤ |t|) (hx : S.x G.c t ∈ Icc a b) :
    |G.f (gradeOrder k) S S.e t - G.f (gradeOrder k) S 0 t| ≤
      M*(L^k+L^k) / |t|^2 + M*(D^2+C*D)*S.η/|t| := by
  have hp := hu.pos.trans_le ht
  have hw := hs.place hb.ok.pos hx
  have hn := hu.ne ht
  have hd := farSet_mem g q k (side_mem hn) hw hx
  have hh := (hf _ hd _ (hb.near hs hr hu ht (e := S.e) (by simp) _ _ _)).2 _
    (hb.near hs hr hu ht (e := 0) (by simp) _ _ _)
  rw [← hs.H_model hb.ok.pos hn hx (hb.regular S.e (by simp) _ hx),
    ← hs.H_model hb.ok.pos hn hx (hb.regular 0 (by simp) _ hx),G.absc_H _ _ _ hn,
    G.absc_H _ _ _ hn,← sub_div,abs_div,abs_of_pos hp] at hh
  have h' := hj.data hs hr hb.ok hC hu ht hD (hw.2.trans hD') (sgn t) (S.α*|t|) (S.x G.c t)
  apply ((div_le_iff₀ hp).mp (hh.trans (mul_le_mul_of_nonneg_left h' (zero_le_one.trans hM)))).trans
  exact le_of_eq (by field_simp; ring)

end Graded
end ReturnLaws
