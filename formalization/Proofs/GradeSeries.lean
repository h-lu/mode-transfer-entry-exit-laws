module

public import Statement
public import Proofs.GradeDuhamel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Iterating the identity with the actual central rate, including the last term -/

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

def omitted (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (j : ℕ) (t : ℝ) :=
  G.inside k R₀ C₀ S t (-R) - ∑ i ∈ Finset.range j, G.iterate k R₀ C₀ R S i t

@[simp] theorem omitted_zero (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (t : ℝ) :
    G.omitted k R₀ C₀ R S 0 t = G.inside k R₀ C₀ S t (-R) := by simp [omitted]

theorem omitted_succ (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (j : ℕ) :
    G.omitted k R₀ C₀ R S (j+1) = fun t =>
      G.omitted k R₀ C₀ R S j t - G.iterate k R₀ C₀ R S j t := by
  funext t
  rw [omitted,Finset.sum_range_succ,omitted,sub_add_eq_sub_sub]

theorem iterate_succ (G : Graded n g q) (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (j : ℕ) :
    G.iterate k R₀ C₀ R S (j+1) =
      G.layer k R₀ C₀ S (-R) (G.iterate k R₀ C₀ R S j) := by
  funext t
  rw [iterate,layer]

namespace Segment
variable (h : G.Segment k a b (-R) R S)
include h

theorem iterate_cont (R₀ C₀ : ℝ) (j : ℕ) :
    ContinuousOn (G.iterate k R₀ C₀ R S j) (Icc (-R) R) := by
  induction j with
  | zero =>
    rw [show G.iterate k R₀ C₀ R S 0 = fun t => G.kernel S t (-R) from
      funext (fun t => by rw [iterate])]
    exact (G.kernel_fwd S _).continuousOn
  | succ j ih =>
    rw [iterate_succ]
    exact h.layer_cont _ _ ih

theorem omitted_cont (R₀ C₀ : ℝ) (j : ℕ) :
    ContinuousOn (G.omitted k R₀ C₀ R S j) (Icc (-R) R) :=
  (h.inside_cont _ _).sub (continuousOn_finsetSum _ fun i _ => h.iterate_cont R₀ C₀ i)

theorem residual (R₀ C₀ : ℝ) (j : ℕ) (ht : t ∈ Icc (-R) R) :
    G.omitted k R₀ C₀ R S (j+1) t =
      G.layer k R₀ C₀ S (-R) (G.omitted k R₀ C₀ R S j) t := by
  induction j with
  | zero =>
    rw [omitted_succ]
    dsimp only
    rw [omitted_zero,iterate,h.duhamel R₀ C₀ ht,add_sub_cancel_left,layer]
    simp only [omitted_zero]
  | succ j ih =>
    rw [omitted_succ]
    dsimp only
    rw [ih,iterate_succ]
    rw [G.omitted_succ,h.layer_sub R₀ C₀ (h.omitted_cont R₀ C₀ j) (h.iterate_cont R₀ C₀ j) ht]


theorem residual_bound (hc : 0 < C)
    (hp : ∀ t s, s ≤ t → ‖G.kernel S t s‖ ≤ C)
    (hb : ∀ t ∈ Icc (-R) R, ‖G.centralB k R₀ C₀ S t‖ ≤ C)
    (hw : ∀ t ∈ Icc (-R) R, ‖G.inside k R₀ C₀ S t (-R)‖ ≤ M)
    (j : ℕ) (ht : t ∈ Icc (-R) R) :
    ‖G.omitted k R₀ C₀ R S j t‖ ≤ M * ((C^2/S.η) * |t-(-R)|)^j / (j.factorial:ℝ) := by
  have he := h.phys.tiny.eta_pos
  induction j generalizing t with
  | zero => simpa using hw t ht
  | succ j ih =>
    rw [h.residual _ _ j ht,layer,norm_smul,Real.norm_of_nonneg (one_div_pos.mpr he).le]
    let L := C^2/S.η
    calc
      _ ≤ 1/S.η * (C^2*(M*L^j/(j.factorial:ℝ)) * (|t-(-R)|^(j+1)/(j+1:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Volterra.integral_power_bound
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hs' : s ∈ Icc (-R) R := ⟨hs.1,hs.2.trans ht.2⟩
        have hk := (norm_mul_le _ _).trans
          (mul_le_mul (hp t s hs.2) (hb s hs') (norm_nonneg _) hc.le)
        refine (norm_mul_le _ _).trans ((mul_le_mul hk (ih hs') (norm_nonneg _)
          (mul_nonneg hc.le hc.le)).trans_eq ?_)
        unfold L
        rw [mul_pow]
        ring
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_mul_eq_div_div,mul_pow,pow_succ _ j]
        unfold L
        ring

end Segment


theorem factorial_depth (he : 0 < η) (hx : 0 ≤ x)
    (hc : Real.exp 1*x + K ≤ CK) (hj : CK/η ≤ (j:ℝ)) :
    (x/η)^j / (j.factorial:ℝ) ≤ Real.exp (-K/η) := by
  have ht := Real.pow_div_factorial_le_exp (Real.exp 1*(x/η)) (by positivity) j
  rw [mul_pow,Real.exp_one_pow,mul_div_assoc] at ht
  refine ((le_div_iff₀' (Real.exp_pos (j:ℝ))).mpr ht).trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp]
  have hh := (div_le_iff₀ he).mp hj
  field_simp
  linarith only [hh,hc]

def series (G : Graded n g q) (k : ℕ) (R₀ C₀ R CK : ℝ) (S : Scale q) :=
  ∑ i ∈ Finset.range (⌈CK/S.η⌉₊+1), G.iterate k R₀ C₀ R S i R

theorem Short.series_bound (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (R₀ C₀ K : ℝ) :
    ∀ᶠ CK : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ M : ℝ,
      (∀ t ∈ Icc (-R) R, ‖G.inside k R₀ C₀ S t (-R)‖ ≤ M) →
      ‖G.inside k R₀ C₀ S R (-R) - G.series k R₀ C₀ R CK S‖ ≤ M * Real.exp (-K/S.η) := by
  obtain ⟨C,hc,hp,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.kernel_bound.and
    (hs.variable_bound hr hR R₀ C₀))).exists
  filter_upwards [eventually_ge_atTop (Real.exp 1*(C^2*|R-(-R)|) + K)] with CK hCK
  filter_upwards [hs.segment hr hR,hh] with S hS hb M hw
  let j := ⌈CK/S.η⌉₊+1
  have ht := right_mem_Icc.mpr hS.span
  have hm := (norm_nonneg _).trans (hw R ht)
  change ‖G.omitted k R₀ C₀ R S j R‖ ≤ _
  refine (hS.residual_bound hc (hp _ hS.phys.tiny) hb hw j ht).trans ?_
  rw [mul_div_assoc,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (factorial_depth hS.phys.tiny.eta_pos
    (by positivity) hCK ?_) hm
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

end Graded
end ReturnLaws

