module

public import Statement
public import Proofs.GradeDrift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Taylor margin retained for the physical output at the right section -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}

theorem retained_power (hS : Tiny S) (hk : 0 < K) (hc : 0 < C)
    (hm : C^8*K*S.e ≤ 1) :
    C^4/S.e^(2*k) * (K*S.e^(gradeOrder k+1)) * (C^4/S.e^(2*k)) ≤ S.α^(k-1)*S.e^6 := by
  have he := hS.eps
  calc
    _ ≤ C^4/S.e^(2*k) * (K*S.e^(2*k+2*k+(k-1)+7)) * (C^4/S.e^(2*k)) := by
      have hh : S.e^(gradeOrder k+1) ≤ S.e^(2*k+2*k+(k-1)+7) :=
        pow_le_pow_of_le_one he.le hS.e_one (by unfold gradeOrder; omega)
      gcongr
    _ = C^8*K*S.e*(S.e^(k-1)*S.e^6) := by
      rw [pow_add,pow_add,pow_add]
      field_simp
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) hm).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hS.e_alpha _) (by positivity))

def Margin (G : Graded n g q) (k : ℕ) (a b C : ℝ) (S : Scale q) :=
  ∀ x ∈ Icc a b, ∀ D : Op g, Dilation D k S.e C → ∀ z : Vec n,
    gauge g (G.defect k S D x z) ≤ S.α^(k-1)*S.e^5 * gauge g z

theorem Short.margin (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hc : BlockCost n g C) :
    ∀ᶠ S in G.scales k ζ L, G.Margin k a b C S := by
  obtain ⟨K,hk,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hs.full_error (gradeOrder k) ζ L)).exists
  have ht := (G.scale_e₀ k ζ L).const_mul (C^8*K)
  have hc' := (G.scale_e₀ k ζ L).const_mul (C^2)
  rw [mul_zero] at ht hc'
  filter_upwards [hs.tiny hr,hh,ht.eventually (gt_mem_nhds zero_lt_one),
    hc'.eventually (gt_mem_nhds zero_lt_one)] with S hS hE ht' hu x hx D hd z
  have h := hd.cost hc hS
  have hp := (norm_nonneg _).trans h.1
  have hn : ‖G.defect k S D x‖ ≤ S.α^(k-1)*S.e^6 :=
    (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul h.2 (hE x hx) (norm_nonneg _) hp)) h.1 (norm_nonneg _)
      (mul_nonneg hp ((norm_nonneg _).trans (hE x hx)))).trans
        (retained_power hS hk hc.pos ht'.le))
  have he := hS.eps
  have ha := hS.pos
  have hC := hc.pos
  have hz := gauge_nonneg g z
  calc
    _ ≤ C * (S.α^(k-1)*S.e^6 * (C * gauge g z)) :=
      (hc.gauge_le _).trans (mul_le_mul_of_nonneg_left (((G.defect k S D x).le_opNorm z).trans
        (mul_le_mul hn (hc.norm_le z) (norm_nonneg _) (by positivity))) hC.le)
    _ = C^2 * S.e * (S.α^(k-1)*S.e^5 * gauge g z) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hu.le

theorem Margin.low (hm : G.Margin k a b C S) (he : G.Errors k a b C S)
    (hx : x ∈ Icc a b) (hd : Dilation D₁ k S.e C) (y : Vec n) :
    ‖(1/(S.η*S.α)) • sndC g n (G.defect k S D₁ x y)‖ ≤
      S.α^(k-1)*S.e^3 * gauge g y := by
  have hε := he.tiny.eps
  have ha := he.tiny.pos
  have hη := he.tiny.eta_pos
  have hy := gauge_nonneg g y
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(S.η*S.α)),one_div,
    inv_mul_le_iff₀ (by positivity)]
  refine (le_max_right _ _).trans ((hm x hx D₁ hd y).trans ?_)
  calc
    _ = S.e*S.e*(S.α^(k-1)*S.e^3 * gauge g y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul he.tiny.e_eta he.tiny.e_alpha hε.le hη.le) (by positivity)

theorem Errors.high (he : G.Errors k a b C S) (hx : x ∈ Icc a b)
    (hd : Dilation D₁ k S.e C) (y : Vec n) :
    ‖(1/S.η) • ((1/S.α) • fstC g n (G.defect k S D₁ x y))‖ ≤ S.e^3 * gauge g y := by
  have hε := he.tiny.eps
  have hη := he.tiny.eta_pos
  have hy := gauge_nonneg g y
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/S.η),one_div,inv_mul_le_iff₀ hη]
  refine (le_max_left _ _).trans ((he.project hx hd y).trans ?_)
  calc
    _ = S.e * (S.e^3 * gauge g y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he.tiny.e_eta (by positivity)

end Graded
end ReturnLaws
