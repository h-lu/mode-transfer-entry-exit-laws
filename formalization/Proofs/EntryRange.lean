module

public import Statement
public import Proofs.LayerCoupled
public import Proofs.EntryFrozen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An open parameter interval and bounded jets of the stopped driver -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}


def zone (H : R.Gauge) : Zone (Vec q) := ⟨K,Ioo (-H.r) H.r,isOpen_Ioo⟩
def rate (H : R.Gauge) (i : Vec q) := (D i).lam (D i).a + H.μ

theorem param (he : e ∈ H.zone.params) : |e| ≤ H.r := (abs_lt.mpr he).le

theorem rate_neg (H : R.Gauge) (hi : i ∈ K) : H.rate i ≤ -(2*H.μ) := by
  unfold rate
  linarith only [H.start hi,H.damping]

theorem rate_le (H : R.Gauge) (hi : i ∈ K) : H.rate i ≤ 0 := by
  linarith only [H.rate_neg hi,H.damping]

theorem parameter_jet (H : R.Gauge) (k : ℕ) : Jet H.zone k 0 (fun _ _ => id) := by
  refine ⟨fun _ _ _ _ _ _ => contDiffAt_id,fun j _ τ hτ => ⟨1,one_pos,?_⟩⟩
  intro i hi t ht e he
  rw [nth,iteratedDeriv_id,Pi.zero_apply,zero_add,one_mul]
  apply le_trans _ (Real.one_le_exp (mul_nonneg hτ.le ht))
  rw [Real.norm_eq_abs]
  split
  · exact (param he).trans H.small
  split <;> norm_num

def BoundedStop (X : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ C > 0, ∀ e, ‖iteratedDeriv j X e‖ ≤ C

theorem power_exp {τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) (j : ℕ) :
    t^j ≤ ((j.factorial:ℝ)/τ^j) * Real.exp (τ*t) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hτ.le ht) j
  rw [mul_pow] at h
  have hf : 0 < (j.factorial:ℝ) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (τ^j),mul_comm (j.factorial:ℝ)]
  exact (div_le_iff₀ hf).mp h

namespace Walk
variable (F : H.Walk X)

include F in
theorem stopped_jet (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k 0 (fun _ t e => X (e*t)) := by
  refine ⟨fun _ _ t _ e _ => F.cdX.contDiffAt.comp e (f := fun e : ℝ => e*t)
    (by fun_prop),fun j _ τ hτ => ?_⟩
  obtain ⟨C,hC,h⟩ := hb j
  refine ⟨C * ((j.factorial:ℝ)/τ^j),by positivity,?_⟩
  intro i _ t ht e _
  have he : (fun e => X (e*t)) = fun e => X (t*e) := funext fun _ => congrArg X (mul_comm _ _)
  rw [nth,he,iteratedDeriv_comp_const_mul (F.cdX.of_le (by simp)),norm_mul,Real.norm_of_nonneg
    (pow_nonneg ht _),Pi.zero_apply,zero_add,mul_comm (t^j),mul_assoc]
  exact mul_le_mul (h _) (power_exp ht hτ j) (pow_nonneg ht _) hC.le

def location (D : Vec q → Passage n d m) (X : ℝ → ℝ) (i : Vec q) (t e : ℝ) : Place q :=
  ((i,(D i).a),loc X (D i) e t,e)

include F in
theorem location_jet (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k 0 (location D X) := by
  have hh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Vec q → E}
      (hc : ContinuousOn z K) : Jet H.zone k 0 (fun i _ _ => z i) := by
    obtain ⟨C,hC⟩ := R.base.compact.exists_bound_of_continuousOn hc
    apply Jet.fixed
    exact Bound.rate ⟨max 1 C,lt_max_of_lt_left one_pos,fun i hi _ _ _ _ =>
      (hC i hi).trans (le_max_right _ _)⟩
  exact (hh (continuousOn_id.prodMk R.base.entry_cont)).pair
    (((hh R.base.entry_cont).add (F.stopped_jet hb k)).pair (H.parameter_jet k))

def slow (δ : ℝ) : Field (Vec q) (Vec d) := fun i t e => F.W i δ e t
def quick (δ : ℝ) : Field (Vec q) (Vec n) := fun i t e => F.Y i δ e t
def data (δ : ℝ) : Field (Vec q) (Site q d × Vec n) := fun i t e => F.args i δ e t
def rest (δ : ℝ) : Field (Vec q) (Site q d × Vec n) := fun i t e => ((F.data δ i t e).1,0)

theorem slow_smooth (δ : ℝ) : Smooth H.zone (F.slow δ) :=
  fun i _ t _ e _ => (F.W_cd i δ).contDiffAt.comp e (f := fun e => (e,t)) (by fun_prop)

theorem quick_smooth (δ : ℝ) : Smooth H.zone (F.quick δ) :=
  fun i _ t _ e _ => (F.Y_cd i δ).contDiffAt.comp e (f := fun e => (e,t)) (by fun_prop)

theorem data_bound (hδ : H.Tiny δ) : Bound H.zone (F.data δ) := by
  obtain ⟨C,hC⟩ := (centers R.base).exists_bound_of_continuousOn continuousOn_id
  refine ⟨H.r + |C|,add_pos_of_pos_of_nonneg H.radius (abs_nonneg _),?_⟩
  intro i hi t ht e he
  have hd := max_lt_iff.mp (F.interior hi hδ (param he) ht)
  have hh := delta_dist D (F.loc_mem i e t) (param he) hd.1.le hd.2.le
  apply (norm_le_norm_sub_add (F.data δ i t e) (center D i,(0:Vec n))).trans
  rw [← dist_eq_norm]
  exact add_le_add hh ((hC _ ⟨⟨i,hi⟩,rfl⟩).trans (le_abs_self _))

theorem rest_bound (hδ : H.Tiny δ) : Bound H.zone (F.rest δ) := by
  obtain ⟨C,hC,h⟩ := F.data_bound hδ
  refine ⟨C,hC,fun i hi t ht e he => ?_⟩
  have h₁ := h i hi t ht e he
  rw [Prod.norm_def] at h₁
  rw [rest,Prod.norm_def,norm_zero]
  exact max_le ((le_max_left _ _).trans h₁) hC.le

theorem slow_bound (hδ : H.Tiny δ) : Bound H.zone (F.slow δ) := by
  obtain ⟨C,hC,h⟩ := F.data_bound hδ
  refine ⟨C,hC,fun i hi t ht e he => ?_⟩
  have h₁ := h i hi t ht e he
  rw [Prod.norm_def,Prod.norm_def] at h₁
  exact (le_max_right _ _).trans ((le_max_left _ _).trans h₁)

theorem quick_rate (hδ : H.Tiny δ) : Layer.Rate H.zone H.rate (F.quick δ) :=
  Layer.Rate.of_estimate (show 0 < 2*H.M*δ by have := H.Mpos; have := hδ.1; positivity)
    (fun _ hi _ ht _ he => F.decay hi hδ (param he) ht)

theorem inputs (hb : BoundedStop X) (hw : Jet H.zone k 0 (F.slow δ))
    (hy : Jet H.zone k H.rate (F.quick δ)) :
    Twin H.zone k H.rate (F.data δ) (F.rest δ) :=
  (Twin.same H.rate ((F.location_jet hb _).pair hw)).pair
    (Twin.null hy fun _ hi => H.rate_le hi)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
