module

public import Statement
public import Proofs.GradeLog
public import Proofs.GradeWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform polynomial costs and conversion to a prescribed exponential accuracy -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
variable {F H : Scale q → ℝ}

def PolyCost (G : Graded n g q) (k : ℕ) (ζ L : ℝ) (F : Scale q → ℝ) :=
  ∃ N : ℕ, ∀ᶠ S in G.scales k ζ L, 0 ≤ F S ∧ F S ≤ 1/S.e^N

namespace PolyCost

theorem const (h : 0 ≤ C) : G.PolyCost k ζ L (fun _ => C) := by
  refine ⟨1,?_⟩
  have hh := (G.scale_e₀ k ζ L).const_mul C
  rw [mul_zero] at hh
  filter_upwards [G.scale_ok k ζ L,hh.eventually (gt_mem_nhds zero_lt_one)] with S hS ht
  rw [pow_one]
  exact ⟨h,(le_div_iff₀ hS.eps).mpr ht.le⟩

theorem inv (n : ℕ) : G.PolyCost k ζ L (fun S => 1/S.e^n) := by
  refine ⟨n,?_⟩
  filter_upwards [G.scale_ok k ζ L] with S hS
  have he := hS.eps
  exact ⟨by positivity,le_rfl⟩

theorem div (h : 0 ≤ C) (n : ℕ) : G.PolyCost k ζ L (fun S => C/S.e^n) := by
  obtain ⟨m,hh⟩ := const (G := G) (k := k) (ζ := ζ) (L := L) h
  refine ⟨m+n,?_⟩
  filter_upwards [G.scale_ok k ζ L,hh] with S hS ht
  have he := hS.eps
  rw [pow_add,← div_div]
  exact ⟨by positivity,div_le_div_of_nonneg_right ht.2 (by positivity)⟩

theorem mul (hf : G.PolyCost k ζ L F) (hh : G.PolyCost k ζ L H) :
    G.PolyCost k ζ L (fun S => F S * H S) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hh
  refine ⟨m+n,?_⟩
  filter_upwards [hm,hn] with S ha hb
  refine ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)).trans_eq ?_⟩
  rw [div_mul_div_comm,one_mul,pow_add]

theorem pow (hf : G.PolyCost k ζ L F) (n : ℕ) :
    G.PolyCost k ζ L (fun S => F S ^ n) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m*n,?_⟩
  filter_upwards [hm] with S ha
  refine ⟨pow_nonneg ha.1 _,(pow_le_pow_left₀ ha.1 ha.2 _).trans_eq ?_⟩
  rw [div_pow,one_pow,pow_mul]

theorem add (hf : G.PolyCost k ζ L F) (hh : G.PolyCost k ζ L H) :
    G.PolyCost k ζ L (fun S => F S + H S) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hh
  refine ⟨m+n+1,?_⟩
  filter_upwards [G.scale_ok k ζ L,hm,hn,
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with S hS ha hb ht
  have he := hS.eps
  have ht' : S.e < 1/2 := ht
  have h₁ : S.e ≤ 1 := by linarith
  have hu (j : ℕ) (hj : j ≤ m+n) : 1/S.e^j ≤ 1/S.e^(m+n) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one he.le h₁ hj)
  refine ⟨add_nonneg ha.1 hb.1,((add_le_add ha.2 hb.2).trans
    (add_le_add (hu m (by omega)) (hu n (by omega)))).trans ?_⟩
  rw [pow_succ]
  field_simp
  linarith only [ht']

theorem rpow (hf : G.PolyCost k ζ L F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ S in G.scales k ζ L, F S ≤ S.e^(-A) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m,by positivity,?_⟩
  filter_upwards [G.scale_ok k ζ L,hm] with S hS ha
  rw [Real.rpow_neg hS.eps.le,Real.rpow_natCast,← one_div]
  exact ha.2

theorem small_log (hf : G.PolyCost k ζ L F) (hr : ScaleRange k ζ L) (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ x : ℝ, 0 < x → x ≤ F S → S.η * Real.log x ≤ tol := by
  obtain ⟨m,hm⟩ := hf
  have h := (G.eta_log hr).const_mul (m:ℝ)
  rw [mul_zero] at h
  filter_upwards [G.scale_ok k ζ L,hm,h.eventually (gt_mem_nhds ht)] with S hS ha hb x hx hu
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log hx (hu.trans ha.2)) hS.eta_pos.le).trans ?_
  rw [one_div,Real.log_inv,Real.log_pow]
  have hb' : (m:ℝ) * (S.η*logScale S.e) < tol := hb
  rw [logScale_eq] at hb'
  linarith only [hb']

theorem loss_lower (hf : G.PolyCost k ζ L F) (hr : ScaleRange k ζ L) (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ z : ℝ, |z| ≤ F S → ↑(-tol) ≤ loss S.η z := by
  filter_upwards [hf.small_log hr ht] with S h z hz
  rw [loss]
  split_ifs with he
  · exact le_top
  rw [WithTop.coe_le_coe,neg_mul,neg_le_neg_iff]
  exact h _ (abs_pos.mpr he) hz

theorem exp_bound (hf : G.PolyCost k ζ L F) (hr : ScaleRange k ζ L) (ht : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, F S ≤ Real.exp (tol/S.η) := by
  filter_upwards [G.scale_ok k ζ L,hf.small_log hr ht] with S hS hh
  rcases lt_or_ge 0 (F S) with hp|hp
  · rw [← Real.log_le_log_iff hp (Real.exp_pos _),Real.log_exp,le_div_iff₀ hS.eta_pos,mul_comm]
    exact hh _ hp le_rfl
  exact hp.trans (Real.exp_pos _).le

theorem absorb (hf : G.PolyCost k ζ L F) (hr : ScaleRange k ζ L) (K : ℝ) :
    ∀ᶠ S in G.scales k ζ L,
      F S * Real.exp (-(K+1)/S.η) ≤ Real.exp (-K/S.η) := by
  filter_upwards [hf.exp_bound hr zero_lt_one] with S hx
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← add_div]
  ring_nf

theorem absorb_power (hf : G.PolyCost k ζ L F) (hs : G.Short k a b)
    (hr : ScaleRange k ζ L) (K : ℝ) :
    ∀ᶠ S in G.scales k ζ L,
      F S * Real.exp (-(K+1)/S.η) ≤ S.α^(k-1) * Real.exp (-K/S.η) := by
  filter_upwards [hs.tiny hr,((inv (k-1)).mul hf).absorb hr K] with S hS hh
  rw [one_div,mul_assoc,inv_mul_le_iff₀ (pow_pos hS.eps _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS.eps.le hS.e_alpha _)
    (Real.exp_pos _).le)

end PolyCost
end Graded
end ReturnLaws
