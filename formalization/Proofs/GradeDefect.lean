module

public import Statement
public import Proofs.GradeWeights
public import Proofs.GradeCentral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Full conjugated Taylor remainder on both charts -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def defect (G : Graded n g q) (k : ℕ) (S : Scale q) (D : Op g) (x : ℝ) :=
  liftOp n D.inverse * G.remainder (gradeOrder k) (S.ξ,S.e,x) * liftOp n D

theorem Dilation.cost {D : Op g} (hd : Dilation D k S.e C) (hc : BlockCost n g C)
    (hS : Tiny S) :
    ‖liftOp n D‖ ≤ C^4 / S.e^(2*k) ∧ ‖liftOp n D.inverse‖ ≤ C^4 / S.e^(2*k) := by
  have h₁ : 1 ≤ dilationCost k S.e C := one_le_pow₀ (hS.cost hc.large k)
  have he : C^2 * dilationCost k S.e C = C^4 / S.e^(2*k) := by
    rw [dilationCost,div_pow,← mul_div_assoc,← pow_mul,← pow_add,Nat.mul_comm k]
  exact ⟨(hc.lift_le h₁ hd.bound).trans_eq he,(hc.lift_le h₁ hd.back).trans_eq he⟩

theorem reduced_power (hS : Tiny S) (hk : 0 < K) (hc : 0 < C)
    (hm : C^8*K*S.e ≤ 1) :
    C^4/S.e^(2*k) * (K*S.e^(gradeOrder k+1)) * (C^4/S.e^(2*k)) ≤ S.e^6 := by
  have he := hS.eps
  calc
    _ ≤ C^4/S.e^(2*k) * (K*S.e^(2*k+2*k+7)) * (C^4/S.e^(2*k)) := by
      have hh : S.e^(gradeOrder k+1) ≤ S.e^(2*k+2*k+7) :=
        pow_le_pow_of_le_one he.le hS.e_one (by unfold gradeOrder; omega)
      gcongr
    _ = C^8*K*S.e*S.e^6 := by
      rw [pow_add,pow_add]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hm

theorem Short.defect_norm (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hc : BlockCost n g C) :
    ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc a b, ∀ D : Op g, Dilation D k S.e C →
      ‖G.defect k S D x‖ ≤ S.e^6 := by
  obtain ⟨K,hk,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hs.full_error (gradeOrder k) ζ L)).exists
  have ht := (G.scale_e₀ k ζ L).const_mul (C^8*K)
  rw [mul_zero] at ht
  filter_upwards [hs.tiny hr,hh,ht.eventually (gt_mem_nhds zero_lt_one)]
    with S hS hE ht' x hx D hd
  have h := hd.cost hc hS
  have hp := (norm_nonneg _).trans h.1
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h.2 (hE x hx) (norm_nonneg _) hp)) h.1 (norm_nonneg _)
    (mul_nonneg hp ((norm_nonneg _).trans (hE x hx)))).trans
      (reduced_power hS hk hc.pos ht'.le))

structure Errors (G : Graded n g q) (k : ℕ) (a b C : ℝ) (S : Scale q) : Prop where
  tiny : Tiny S
  valid : Valid g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) a b S.e
  dist : ∀ t, S.x G.c t ∈ Icc a b → S.e*|t| ≤ 1
  norm : ∀ x ∈ Icc a b, ∀ D : Op g, Dilation D k S.e C → ‖G.defect k S D x‖ ≤ S.e^6
  value : ∀ x ∈ Icc a b, ∀ D : Op g, Dilation D k S.e C → ∀ z : Vec n,
    gauge g (G.defect k S D x z) ≤ S.e^5 * gauge g z

theorem Short.errors (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hc : BlockCost n g C) :
    ∀ᶠ S in G.scales k ζ L, G.Errors k a b C S := by
  have ht := (G.scale_e₀ k ζ L).const_mul (C^2)
  rw [mul_zero] at ht
  filter_upwards [hs.tiny hr,hs.reduce ζ L (gradeOrder k),hs.times hr,hs.defect_norm hr hc,
    ht.eventually (gt_mem_nhds zero_lt_one)] with S hS hv ht' hn hc'
  refine ⟨hS,hv,ht',hn,?_⟩
  intro x hx D hd z
  have he := hS.eps
  have h := hc.pos
  have hz := gauge_nonneg g z
  calc
    _ ≤ C * (S.e^6 * (C * gauge g z)) :=
      (hc.gauge_le _).trans (mul_le_mul_of_nonneg_left (((G.defect k S D x).le_opNorm z).trans
        (mul_le_mul (hn x hx D hd) (hc.norm_le z) (norm_nonneg _) (by positivity))) h.le)
    _ = C^2 * S.e * (S.e^5 * gauge g z) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc'.le


theorem allowance_margin (g : ℕ) :
    Small fun η => 0 < allowance g η ∧ allowance g η ≤ 1 ∧ η ≤ allowance g η ^ g := by
  filter_upwards [self_mem_nhdsWithin,logScale_tendsto.eventually (eventually_ge_atTop 1),
    (allowance_limit g).eventually (gt_mem_nhds zero_lt_one)] with η hη hl hd
  have hp := zero_lt_one.trans_le hl
  have h := allowance_pos g hη hp
  refine ⟨h,hd.le,?_⟩
  calc
    η ≤ η * logScale η := le_mul_of_one_le_right (le_of_lt hη) hl
    _ = _ := (Frozen.allowance_power g hη hp).symm
    _ ≤ _ := pow_le_pow_of_le_one h.le hd.le (by omega)

theorem Errors.project {D : Op g} (h : G.Errors k a b C S) (hx : x ∈ Icc a b)
    (hd : Dilation D k S.e C) (z : Vec n) :
    max ‖(1/S.α) • fstC g n (G.defect k S D x z)‖ ‖sndC g n (G.defect k S D x z)‖ ≤
      S.e^4 * gauge g z := by
  have he := h.tiny.eps
  have ha := h.tiny.pos
  have hv := h.value x hx D hd z
  have hz := gauge_nonneg g z
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/S.α)]
  apply max_le
  · rw [one_div,inv_mul_le_iff₀ ha]
    refine (le_max_left _ _).trans (hv.trans ?_)
    rw [← mul_assoc,mul_comm S.α,pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.tiny.e_alpha
      (by positivity)) hz
  exact (le_max_right _ _).trans (hv.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one he.le h.tiny.e_one (by decide)) hz))

end Graded
end ReturnLaws

