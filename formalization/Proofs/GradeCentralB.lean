module

public import Statement
public import Proofs.GradeKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform boundedness of the full variable part on every fixed scaled interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}

def priceAt (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (t : ℝ) :=
  G.f (gradeOrder k) S S.e t + bump g R₀ C₀ S.η t

theorem plus_point (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (ha : 0 < S.α) (t : ℝ) :
    G.plusRate k R₀ C₀ S (S.x G.c t) = G.lc + S.α*G.priceAt k R₀ C₀ S t := by
  rw [plusRate,t_x ha,priceAt]

theorem centralB_eq (G : Graded n g q) (hg : g ≤ n) (k : ℕ) (R₀ C₀ : ℝ)
    (ha : 0 < S.α) (t : ℝ) :
    G.centralB k R₀ C₀ S t =
      G.scaledGen k S (S.x G.c t) (G.plusRate k R₀ C₀ S (S.x G.c t)) - G.stable S := by
  rw [centralB,scaledGen,G.central_inv hg ha,G.gen_eq,transformed]

theorem Central.price (hc : G.Central k R M S) (hd : 0 < allowance g S.η)
    (hd' : allowance g S.η ≤ 1) (ht : t ∈ Icc (-R) R) (R₀ C₀ : ℝ) :
    |G.priceAt k R₀ C₀ S t| ≤ M+|C₀| := by
  refine (abs_add_le _ _).trans (add_le_add (hc.rate _ ht) ?_)
  by_cases h : |t| ≤ R₀
  · rw [show bump g R₀ C₀ S.η t = C₀ * allowance g S.η from ite_eq_left h,
      abs_mul,abs_of_pos hd]
    exact mul_le_of_le_one_right (abs_nonneg _) hd'
  rw [show bump g R₀ C₀ S.η t = 0 from ite_eq_right h,abs_zero]
  exact abs_nonneg _

theorem Physical.centralB_parts (hp : G.Physical k a b S) (hg : g ≤ n)
    (hx : S.x G.c t ∈ Icc a b) (R₀ C₀ : ℝ) (z : Vec n) :
    let f := G.priceAt k R₀ C₀ S t
    let w := G.defect k S (G.weights S.α) (S.x G.c t) z
    fstC g n (G.centralB k R₀ C₀ S t z) =
      G.F (gradeOrder k) S S.e t (fstC g n z) - f • fstC g n z + (1/S.α) • fstC g n w ∧
    sndC g n (G.centralB k R₀ C₀ S t z) =
      (1/S.α) • ((G.coreAt k S t f-G.coreStable) (sndC g n z)) + (1/S.α) • sndC g n w := by
  dsimp only
  rw [centralB_eq _ hg _ _ _ hp.tiny.pos,G.plus_point _ _ _ hp.tiny.pos,sub_apply,
    map_sub,map_sub,(hp.read_scaled hg hx _ _).1,(hp.read_scaled hg hx _ _).2,
    (G.stable_parts hg _ _).1,(G.stable_parts hg _ _).2,sub_zero,
    G.scaled_star _ hp.tiny.pos,coreAt,sub_apply,smul_add,smul_sub,add_sub_right_comm]
  exact ⟨rfl,rfl⟩


theorem Errors.core_perturb (he : G.Errors k a b C S)
    (hx : S.x G.c t ∈ Icc a b) (hd : Dilation P k S.e C) (z : Vec n) :
    gauge g ((1/S.α) • G.defect k S P (S.x G.c t) z) ≤ gauge g z := by
  have h := he.tiny
  have ha := h.pos
  rw [gauge_smul,abs_of_pos (by positivity : 0 < 1/S.α),one_div,inv_mul_le_iff₀ ha]
  exact (he.value _ hx _ hd z).trans (mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one h.eps.le h.e_one (by decide)).trans h.e_alpha) (gauge_nonneg g z))

theorem read_norm {U : Op n} (hc : BlockCost n g C) (hk : 0 ≤ K)
    (hb : ∀ z : Vec n, gauge g (U z) ≤ K * gauge g z) :
    ‖U‖ ≤ C*K*C := by
  have hp := hc.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [mul_assoc,mul_assoc]
  exact (hc.norm_le _).trans (mul_le_mul_of_nonneg_left ((hb z).trans
    (mul_le_mul_of_nonneg_left (hc.gauge_le _) hk)) hp.le)


theorem centralB_norm (hs : G.Short k a b) (hp : G.Physical k a b S)
    (he : G.Errors k a b C S) (hc : BlockCost n g C)
    (hx : S.x G.c t ∈ Icc a b) (hm : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hF : ‖G.F (gradeOrder k) S S.e t‖ ≤ M)
    (hf : |G.priceAt k R₀ C₀ S t| ≤ K)
    (hl : ‖G.coreAt k S t (G.priceAt k R₀ C₀ S t) - G.coreStable‖ ≤ D*S.α) :
    ‖G.centralB k R₀ C₀ S t‖ ≤ C*(M+K+D+1)*C := by
  refine read_norm hc (by positivity) ?_
  intro z
  have hz := gauge_nonneg g z
  have hp' := he.core_perturb hx (hs.weights_dilation hp.tiny hc) z
  rw [gauge,map_smul,map_smul,max_le_iff] at hp'
  obtain ⟨h₁,h₂⟩ := hp.centralB_parts hs.subdim hx R₀ C₀ z
  rw [gauge,h₁,h₂,max_le_iff]
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hp'.1).trans ?_)
    rw [norm_smul,Real.norm_eq_abs]
    have hv := ((G.F (gradeOrder k) S S.e t).le_opNorm (fstC g n z)).trans
      (mul_le_mul hF (show ‖fstC g n z‖ ≤ gauge g z from le_max_left _ _) (norm_nonneg _) hm)
    have hw := mul_le_mul hf (show ‖fstC g n z‖ ≤ gauge g z from le_max_left _ _)
      (norm_nonneg _) hK
    linarith only [hv,hw,mul_nonneg hD hz]
  have ha := hp.tiny.pos
  refine (norm_add_le _ _).trans ((add_le_add le_rfl hp'.2).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/S.α)]
  have hv := ((G.coreAt k S t (G.priceAt k R₀ C₀ S t) - G.coreStable).le_opNorm
    (sndC g n z)).trans (mul_le_mul hl (show ‖sndC g n z‖ ≤ gauge g z from le_max_right _ _)
      (norm_nonneg _) (by positivity))
  have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/S.α)
  rw [show 1/S.α * (D*S.α*gauge g z) = D*gauge g z by field_simp] at hh
  linarith only [hh,mul_nonneg hm hz,mul_nonneg hK hz]

theorem Short.variable_bound (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (R₀ C₀ : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ t ∈ Icc (-R) R,
      ‖G.centralB k R₀ C₀ S t‖ ≤ H := by
  obtain ⟨C,hc⟩ := (block_cost n g).exists
  obtain ⟨M,hm,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hs.central_bounds hr R)).exists
  obtain ⟨D,hD,hv⟩ := ((eventually_ge_atTop (0:ℝ)).and (hs.core_change hr hR (M+|C₀|))).exists
  filter_upwards [eventually_ge_atTop (C*(M+(M+|C₀|)+D+1)*C)] with H hH
  filter_upwards [hs.physical hr,hs.errors hr hc,hs.center_small hr R zero_lt_one,
    (Short.eta G hr).eventually (allowance_margin g),hb,hv] with S hp he hx hd hB hv' t ht
  have hf := hB.price hd.1 hd.2.1 ht R₀ C₀
  exact (centralB_norm hs hp he hc (hx.2.2 t ht).1 hm (by positivity) hD
    (hB.bound _ ht) hf (hv' _ ht _ hf)).trans hH

end Graded
end ReturnLaws

