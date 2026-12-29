module

public import Statement
public import Proofs.GradeTailModel
public import Proofs.StableBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Simultaneous estimates for the tail data near both limiting faces -/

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

structure TailBox (G : Graded n g q) (k : ℕ) (σ M : ℝ) (p y : TailArgs g q k) : Prop where
  good : Good (G.orient σ) (G.tailModel k σ y) 0
  pair : FirstBounds (G.tailPair k σ) y M
  near : ‖G.tailPair k σ y - G.tailPair k σ p‖ ≤ M*‖y-p‖
  pos : 1/M ≤ G.orient σ (G.tailPair k σ y)
  top : Lyapunov.StablePoint (G.tailTop k σ) y M
  bottom : Lyapunov.StablePoint (G.tailBottom k σ) y M

theorem Short.one_box (hs : G.Short k a b) (K : ℝ) (hσ : σ ∈ sides) :
    ∀ᶠ M : ℝ in atTop, Small fun δ => ∀ p ∈ seeds g q k a b K, ∀ y ∈ ball p δ,
      G.TailBox k σ M p y := by
  let A := seeds g q k a b K
  have hk : IsCompact A := seeds_compact _ _ _ _ _ _
  have hf (p) (hp : p ∈ A) :
      ContDiffAt ℝ ∞ (G.tailModel k σ) p ∧ Good (G.orient σ) (G.tailModel k σ p) 0 ∧
      ContDiffAt ℝ ∞ (G.tailPair k σ) p ∧
      (ContDiffAt ℝ ∞ (G.tailTop k σ) p ∧ Below (G.tailTop k σ p) 0) ∧
      (ContDiffAt ℝ ∞ (G.tailBottom k σ) p ∧ Below (G.tailBottom k σ p) 0) := by
    rcases p with ⟨⟨ξ,e,x⟩,z,X⟩
    obtain ⟨⟨rfl,rfl,hx⟩,rfl,_⟩ := hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.tail_smooth hx hσ X
    obtain ⟨h₅,h₆⟩ := hs.tail_stable hx hσ X
    exact ⟨h₁,hs.tail_good hx hσ X,h₂,⟨h₃,h₅⟩,h₄,h₆⟩
  have hg := near_compact hk (P := fun y => Good (G.orient σ) (G.tailModel k σ y) 0)
    (fun p hp => by
      obtain ⟨d,hd,hh⟩ := (hf _ hp).2.1.local_choice.2
      exact (hf _ hp).1.continuousAt.eventually (hh.mono fun _ h => h.mono hd.le))
  have hl := compact_sup hk (f := fun p => (G.orient σ (G.tailPair k σ p))⁻¹)
    (fun p hp => ((G.orient σ).continuous.continuousAt.comp
      (hf p hp).2.2.1.continuousAt).inv₀ (hf _ hp).2.1.selected.2.ne')
  filter_upwards [eventually_gt_atTop (0:ℝ),hl,
    first_bounds hk (fun p hp => (hf p hp).2.2.1),
    Lyapunov.stable_points hk (fun p hp => (hf p hp).2.2.2.1),
    Lyapunov.stable_points hk (fun p hp => (hf p hp).2.2.2.2)]
    with M hm hl' hu ht hb
  filter_upwards [hl',hg,hu,ht,hb] with δ h₀ h₁ h₂ h₃ h₄ p hp y hy
  have hh := h₁ p hp y hy
  have hv : 0 < G.orient σ (G.tailPair k σ y) := hh.selected.2
  refine ⟨hh,(h₂ _ hp _ hy).1,(h₂ _ hp _ hy).2,?_,h₃ _ hp _ hy,h₄ _ hp _ hy⟩
  rw [one_div,inv_le_iff_one_le_mul₀ hm,mul_comm,← inv_le_iff_one_le_mul₀ hv]
  exact (le_abs_self _).trans (h₀ p hp y hy)

theorem Short.boxes (hs : G.Short k a b) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, Small fun δ => ∀ σ ∈ sides, ∀ p ∈ seeds g q k a b K,
      ∀ y ∈ ball p δ, G.TailBox k σ M p y := by
  filter_upwards [(eventually_all_finite sides_finite).mpr
    (fun _ hσ => hs.one_box K hσ)] with M hM
  exact (eventually_all_finite sides_finite).mpr hM


def point (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) : TailArgs g q k :=
  ((S.ξ,S.e,S.x G.c t),|t|⁻¹,G.coeffs k S S.e)

def seed (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) : TailArgs g q k :=
  ((0,0,S.x G.c t),0,G.coeffs k S S.e)

theorem point_dist (G : Graded n g q) (k : ℕ) (he : 0 < S.e) (t : ℝ) :
    ‖G.point k S t-G.seed k S t‖ = max (max ‖S.ξ‖ S.e) |t|⁻¹ := by
  simp only [point,seed,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
    Real.norm_eq_abs,abs_of_pos he,abs_inv,abs_abs,max_eq_left he.le,
    max_eq_left (inv_nonneg.mpr (abs_nonneg t))]

theorem point_height (S : Scale q) (c t : ℝ) :
    sgn t * (S.x c t-c) = S.α*|t| := by
  rw [Scale.x,add_sub_cancel_left,mul_left_comm]
  congr 1
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [sgn,Real.sign_of_neg h,abs_of_neg h]
  · simp
  simp [sgn,Real.sign_of_pos h,abs_of_pos h]

theorem Short.point_model (hs : G.Short k a b) (ha : 0 < S.α) (ht : t ≠ 0)
    (hx : S.x G.c t ∈ Icc a b) (hh : G.RegularSegment (gradeOrder k) (S.ξ,S.e) (S.x G.c t)) :
    G.tailModel k (sgn t) (G.point k S t) = G.H k S S.e t := by
  simp only [tailModel,tailData,point,point_height,hs.H_model ha ht hx hh]

theorem abs_rate (ht : t ≠ 0) : HasDerivAt (fun x : ℝ => |x|) (sgn t) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · rw [sgn,Real.sign_of_neg h]
    apply (hasDerivAt_id' t).neg.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact abs_of_neg hx
  rw [sgn,Real.sign_of_pos h]
  apply (hasDerivAt_id' t).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx
  exact abs_of_pos hx

theorem sign_abs_one (ht : t ≠ 0) : |sgn t| = 1 := by
  rcases side_cases (side_mem ht) with h | h <;> simp [h]

def pointSpeed (S : Scale q) (t : ℝ) := max S.α (1/|t|^2)

theorem point_rate (G : Graded n g q) (k : ℕ) (ha : 0 < S.α) (ht : t ≠ 0) :
    ∃ v, HasDerivAt (G.point k S) v t ∧ ‖v‖ ≤ pointSpeed S t := by
  refine ⟨_,((hasDerivAt_const t S.ξ).prodMk ((hasDerivAt_const t S.e).prodMk
    (x_deriv S G.c t))).prodMk (((abs_rate ht).inv (abs_ne_zero.mpr ht)).prodMk
      (hasDerivAt_const t (G.coeffs k S S.e))),?_⟩
  simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_pos ha,abs_div,abs_neg,sign_abs_one ht,
    abs_pow,abs_abs,pointSpeed]
  simp only [max_eq_right ha.le,max_eq_left (by positivity : 0 ≤ 1/|t|^2),le_refl]

end Graded
end ReturnLaws

