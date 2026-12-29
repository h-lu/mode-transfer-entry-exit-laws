module

public import Statement
public import Proofs.PassageRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Subexponential cost across arbitrary interior meetings -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Lyapunov
variable {r η s M : ℝ} {A : ℝ → Op n}

theorem Rate.buffer (h : P.Rate e η) (hη : 0 < η) (hL : 0 < L) (hW : P.v-P.a ≤ L)
    (hs : s ∈ Icc P.a P.v) (ht : t ∈ Icc s P.v) :
    (∫ x in s..t, (P.lam x + η/L)) - (∫ x in s..t, P.rate e x) ≤ 2*η := by
  rw [intervalIntegral.integral_add ((h.cont.mono (Icc_subset_Icc hs.1 ht.2)
    ).intervalIntegrable_of_Icc ht.1) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  have hz : (t-s)*(η/L) ≤ η := calc
    _ ≤ L * (η/L) := mul_le_mul_of_nonneg_right (by linarith only [hs.1,ht.2,hW]) (by positivity)
    _ = η := by field_simp
  linarith only [hz,(abs_le.mp (h.segment hs ht)).1]

theorem Rate.absorb (h : P.Rate e η) (he : 0 < e) (hη : 0 < η)
    (hL : 0 < L) (hW : P.v-P.a ≤ L) (hM : M ≤ Real.exp (η/e))
    (hf : OnPairs P.a P.v fun s t => ‖normEvol A (fun x => P.lam x + η/L) e t s‖ ≤ M) :
    OnPairs P.a P.v fun s t => ‖normEvol A (P.rate e) e t s‖ ≤ Real.exp (3*η/e) := by
  intro s hs t ht
  rw [rate_change A _ (fun x => P.lam x + η/L),norm_smul,Real.norm_of_nonneg
    (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left ((hf s hs t ht).trans hM) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← add_div,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith only [h.buffer hη hL hW hs ht]) he.le


theorem Base.buffered_bound (h : Base K D γ) (hη : 0 < η) :
    ∃ r > 0, ∃ M > 0, Small fun e => ∀ i ∈ K, ∀ A : ℝ → Op n,
      Evolves A e (D i).a (D i).v →
      (∀ x ∈ Icc (D i).a (D i).v, ‖A x - (D i).A₀ x‖ ≤ r) →
      OnPairs (D i).a (D i).v (fun s t =>
        ‖normEvol A (fun x => (D i).lam x + η) e t s‖ ≤ M) := by
  let H := fun z : Vec q × ℝ => buffered η ((D z.1).A₀ z.2)
  have hh : ContinuousOn H (sites K D) :=
    h.linear_cont.sub ((h.lam_cont.add continuousOn_const).smul continuousOn_const)
  obtain ⟨C,hC,r,hr,hd⟩ := local_frozen h.sites_compact hh (fun _ _ => buffered_below hη _)
  have hc := one_pos.trans_le hC
  obtain ⟨L,hL,hW⟩ := h.width
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L/r) (by norm_num : (1:ℝ)<2)
  refine ⟨tolerance C/2,half_pos (tolerance_pos hc),(2*C)^(2^j:ℕ),by positivity,?_⟩
  filter_upwards [hd] with e he i hi A ha hp
  let g := fun x => (D i).lam x + η
  have hg : ContinuousOn g (Icc (D i).a (D i).v) := (h.cont_lam hi).add continuousOn_const
  have hs : OnPairs (D i).a (D i).v fun s t =>
      t-s ≤ r → ‖normEvol A g e t s‖ ≤ 2*C := by
    intro s hs t ht hst
    apply (he.1 (i,s) ⟨hi,hs⟩ s t).bounded ha hg hs ht
    intro x hx
    have hx' := Icc_subset_Icc hs.1 ht.2 hx
    have hl := he.2 (i,x) ⟨hi,hx'⟩ (i,s) ⟨hi,hs⟩ (by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact max_le hr.le ((sub_le_sub hx.2 le_rfl).trans hst))
    have ht' : A x - g x • 1 - H (i,s) = (A x - (D i).A₀ x) + (H (i,x) - H (i,s)) := by
      change A x - g x • 1 - _ = _ + ((D i).A₀ x - g x • 1 - _)
      abel
    rw [ht']
    apply (norm_add_le _ _).trans
    linarith only [hp x hx',hl]
  have chain : ∀ s ∈ Icc (D i).a (D i).v, ∀ t ∈ Icc s (D i).v, ∀ y ∈ Icc s t,
      normEvol A g e t y * normEvol A g e y s = normEvol A g e t s :=
    fun _ hs _ ht _ hy => normEvol_chain ha hg ⟨hs.1.trans ht.1,ht.2⟩
      (Icc_subset_Icc hs.1 ht.2 hy) hs
  intro s h₁ t h₂
  apply dyadic_map_bound (V := normEvol A g e) chain (by positivity : 0 ≤ 2*C) hs j s h₁ t h₂
  linarith only [h₁.1,h₂.2,hW i hi,(div_lt_iff₀ hr).mp hj]


theorem Base.subexp (h : Base K D γ) {tol : ℝ} (htol : 0 < tol) :
    ∃ r > 0, Small fun e => ∀ i ∈ K, ∀ A : ℝ → Op n, Evolves A e (D i).a (D i).v →
      (∀ x ∈ Icc (D i).a (D i).v, ‖A x - (D i).A₀ x‖ ≤ r) →
      OnPairs (D i).a (D i).v (fun s t =>
        ‖normEvol A ((D i).rate e) e t s‖ ≤ Real.exp (tol/e)) := by
  obtain ⟨L,hL,hW⟩ := h.width
  have hη : 0 < tol/3 := by positivity
  obtain ⟨r,hr,M,_,hM⟩ := h.buffered_bound (div_pos hη hL)
  refine ⟨r,hr,?_⟩
  filter_upwards [ScaleLimit.pos,h.norms hη,hM,ScaleLimit.grows hη M 0] with e he
    hn hm hc i hi A ha hp
  rw [Real.rpow_zero,mul_one] at hc
  convert (hn i hi).absorb he hη hL (hW i hi) hc.le (hm i hi A ha hp) using 1
  ring_nf

end Passage
end ReturnLaws
