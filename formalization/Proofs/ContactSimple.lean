module

public import Statement
public import Proofs.ContactInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Persistence and displacement of a simple jet zero -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {p g : ℝ → ℝ} {r β D : ℝ}

theorem perturb_zero (hr : 0 < r) (hβ : 0 < β)
    (hc : ∀ x ∈ Icc (z-r) (z+r), DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ g x)
    (hz : p z = 0) (hz' : β ≤ |deriv p z|)
    (hp : ∀ x ∈ Icc (z-r) (z+r), |deriv p x - deriv p z| ≤ β/4)
    (hg : ∀ x ∈ Icc (z-r) (z+r), |deriv g x| ≤ β/4)
    (hg' : |g z| ≤ K*e) (he : 2*K*e < β/2*r) :
    ∃ x, (p+g) x = 0 ∧ |x-z| < r ∧ |x-z| ≤ (K/(β/2))*e ∧
      ∀ y, (p+g) y = 0 → |y-z| < r → y = x := by
  have hd (x) (hx : x ∈ Icc (z-r) (z+r)) : β/2 ≤ |deriv (p+g) x| := by
    rw [deriv_add (hc x hx).1 (hc x hx).2]
    have h₁ := abs_sub_abs_le_abs_sub (deriv p z) (deriv p x)
    rw [abs_sub_comm] at h₁
    have h₂ := abs_sub_abs_le_abs_sub (deriv p x) (deriv p x + deriv g x)
    rw [sub_add_cancel_left,abs_neg] at h₂
    linarith only [hz',hp x hx,hg x hx,h₁,h₂]
  obtain ⟨x,hx,hi,hb,hu⟩ := inverse_zero hr (half_pos hβ)
    (fun x h => (hc x h).1.add (hc x h).2) hd
    (by rw [Pi.add_apply,hz,zero_add]; linarith only [hg',he])
  rw [Pi.add_apply,hz,zero_add] at hb
  exact ⟨x,hx,hi,by rw [div_mul_eq_mul_div,le_div_iff₀' (half_pos hβ)]; exact hb.trans hg',hu⟩

theorem profile_eq (P : Contact d) (n : ℕ) (δ e t : ℝ) :
    (P.jetPoly n δ e + P.residue n δ e) t =
      P.f n δ e (P.radius n δ e*t) / P.radius n δ e^n := by
  rw [Pi.add_apply,residue,add_sub_cancel]

theorem return_scale (P : Contact d) (hR : 0 < P.radius n δ e) (hr : P.radius n δ e*L ≤ T)
    (hh : ∃ x, (P.jetPoly n δ e + P.residue n δ e) x = 0 ∧ |x-z| < r ∧
      |x-z| ≤ C*e ∧ ∀ y, (P.jetPoly n δ e + P.residue n δ e) y = 0 → |y-z| < r → y = x)
    (hi : Icc (z-r) (z+r) ⊆ Icc (-L) L) :
    ∃ t, P.Zero n δ T e t ∧ |t/P.radius n δ e-z| < r ∧
      |t-P.radius n δ e*z| ≤ C*e*P.radius n δ e ∧
      ∀ t', P.Zero n δ T e t' → |t'/P.radius n δ e-z| < r → t' = t := by
  obtain ⟨x,hx,hx',hb,hu⟩ := hh
  have ha := abs_lt.mp hx'
  have h₁ : x ∈ Icc (z-r) (z+r) := ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  rw [P.profile_eq,div_eq_zero_iff,or_iff_left (pow_pos hR n).ne'] at hx
  refine ⟨P.radius n δ e*x,⟨scaled_mem hR hr (hi h₁),hx⟩,
    by rwa [mul_div_cancel_left₀ x hR.ne'],?_,?_⟩
  · rw [← mul_sub,abs_mul,abs_of_pos hR,mul_comm]
    exact mul_le_mul_of_nonneg_right hb hR.le
  intro t' ht' ht''
  have hy := hu (t'/P.radius n δ e) (by
    rw [P.profile_eq,mul_div_cancel₀ _ hR.ne',ht'.2,zero_div]) ht''
  rw [← hy,mul_div_cancel₀ _ hR.ne']


theorem Regular.simple (h : P.Regular n) (hc : P.Controlled) (hδ : 0 < δ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) (hβ : 0 < β) :
    ∃ r > 0, ∃ C > 0, Small fun e => P.SimpleTransfer n δ T e β r C := by
  obtain ⟨M,hM,hg⟩ := h.log_data hc hT ht
  have hm := zero_lt_one.trans_le hM
  let L := P.cutoff n + 1
  have hL := add_pos (P.cutoff_pos n) one_pos
  obtain ⟨D,hD,hd⟩ := P.slope_bound n δ L
  let r := min 1 (β/4/D)
  have hq : 0 < β/4 := by positivity
  have hr : 0 < r := lt_min one_pos (div_pos hq hD)
  let K := M * (max 1 L)^n
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r,hr,K/(β/2),by positivity,?_⟩
  filter_upwards [hg,h.radius_small hc hδ T M (div_pos hT hL),
    ScaleLimit.mul_small K hq,ScaleLimit.mul_small (2*K) (mul_pos (half_pos hβ) hr)]
    with e he hscale hsmall hsmall'
  intro hR z hz hz'
  have h₀ := h.poly_zero he.small hR hz
  have hmem : z ∈ Icc (-L) L := abs_le.mp (h₀.trans (le_add_of_nonneg_right zero_le_one))
  have hs : Icc (z-r) (z+r) ⊆ Icc (-L) L := by
    have h₁ : r ≤ 1 := min_le_left _ _
    obtain ⟨h₂,h₃⟩ := abs_le.mp h₀
    unfold L
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hl : P.radius n δ e * L ≤ T := ((lt_div_iff₀ hL).mp (hscale he)).le
  have hn : 1 ≤ n := by have := h.order; omega
  refine P.return_scale hR hl (perturb_zero hr hβ ?_ hz hz' ?_ ?_ ?_ hsmall') hs
  · intro x hx
    exact ⟨(P.jetPoly_cd n δ e x 1).differentiableAt one_ne_zero,
      (he.residue_cd hR (scaled_mem hR hl (hs hx))).differentiableAt
        (by simp; omega)⟩
  · intro x hx
    have h₁ : |x-z| ≤ r := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact (hd e he.small hR z hmem x (hs hx)).trans ((mul_le_mul_of_nonneg_left
      h₁ hD.le).trans ((le_div_iff₀' hD).mp (min_le_right _ _)))
  · intro x hx
    rw [← iteratedDeriv_one]
    exact (he.uniform_residue hR hl le_rfl hn (hs hx)).trans hsmall.le
  simpa using he.uniform_residue hR hl le_rfl (Nat.zero_le n) hmem

end Contact
end ReturnLaws

