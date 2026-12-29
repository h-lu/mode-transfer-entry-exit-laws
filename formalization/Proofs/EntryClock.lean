module

public import Statement
public import Proofs.EntryRemainder
public import Proofs.LayerLocal
public import Proofs.LayerExpansion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The full entrance clock difference against the terminal slow coordinate -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_error {f : ℝ → E} {T d C : ℝ} (ht : 0 ≤ T) (hd : 0 < d)
    (hf : IntegrableOn f (Ici 0)) (hh : ∀ s ≥ T, ‖f s‖ ≤ C*Real.exp (-d*s)) :
    ‖(∫ t in (0:ℝ)..T, f t) - ∫ t in Ici (0:ℝ), f t‖ ≤ C/d * Real.exp (-d*T) := by
  have hs : Ioc 0 T ⊆ Ici (0:ℝ) := fun _ h => h.1.le
  have hu : Ioi T ⊆ Ici (0:ℝ) := fun _ h => ht.trans h.le
  rw [intervalIntegral.integral_of_le ht,integral_Ici_eq_integral_Ioi,
    ← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set hs) (hf.mono_set hu),sub_add_cancel_left,norm_neg,← integral_Ici_eq_integral_Ioi]
  exact tail hd hh

theorem affine (f : ℝ → E) (a : ℝ) {e : ℝ} (he : 0 < e) (t : ℝ) :
    (∫ s in (0:ℝ)..t, f (a+e*s)) = e⁻¹ • ∫ x in a..a+e*t, f x := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (a+x)) he.ne',
    intervalIntegral.integral_comp_add_left,mul_zero,add_zero]

end Layer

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
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def reading (R : Plant K D γ ρ) (z : Site q d × Vec n) :=
  (R.φ (input z.1 z.2)).1

theorem reading_cd (R : Plant K D γ ρ) : ContDiff ℝ ∞ (reading R) :=
  R.smooth.fst.comp (f := fun z : Site q d × Vec n => input z.1 z.2) (by unfold input; fun_prop)

def delay (δ : ℝ) : Field (Vec q) ℝ :=
  fun i t e => reading R (F.data δ i t e) - reading R (F.endpoint δ i t e)

theorem delay_decays (hδ : H.Tiny δ) (hx : Stop X H.r) :
    Decaying H.zone H.rate (F.delay δ) H.μ := by
  have hb := Stop.reflect_jet H.radius hx
  refine ⟨H.damping,fun _ hi => H.rate_neg hi,?_,fun k =>
    ((F.endpoint_twin hδ hb k).map (F.data_bound hδ) (F.endpoint_bound hδ hb)
      (reading_cd R)).delta⟩
  intro i hi j e he t ht
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (timed (F.delay δ) i)) (e,t) :=
    ((reading_cd R).contDiffAt.comp (e,t) (F.args_cd i δ).contDiffAt).sub
      ((reading_cd R).contDiffAt.comp (e,t) (F.endpoint_cd hi hδ hx he t))
  exact ((variation_at hd j).continuousAt.comp (f := fun t => (e,t))
    (by fun_prop)).continuousWithinAt

theorem delay_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t) :
    let P := D i
    let z := P.a + X (e*t)
    F.delay δ i t e = P.k z (F.W i δ e t) (F.Y i δ e t) e - P.k z (P.star X δ e) 0 e := by
  have hs : |e| ≤ H.r := by rw [abs_of_nonneg he.1]; exact he.2
  have hw := F.terminal_near hi hδ hs
  have hu := F.tube hi hδ hs ht
  have hl := F.loc_actual hi (actual_stop hx he.1) ht
  have he' : e ∈ Icc (-ρ) ρ := ⟨(neg_nonpos.mpr R.radius.le).trans he.1,he.2.trans H.sub⟩
  let z := loc (Stop.reflect X H.r) (D i) e t
  change (R.φ (address D i z (F.W i δ e t) (F.Y i δ e t) e)).1 -
    (R.φ (address D i z (F.terminal i δ e) 0 e)).1 = _
  have hz : z = loc X (D i) e t := by
    unfold z loc
    rw [Stop.pos_arg X (mul_nonneg he.1 ht)]
  rw [hz,R.agrees _ hi _ hl _ (ball_subset_closedBall hu.1) _ (ball_subset_closedBall hu.2) _ he',
      R.agrees _ hi _ hl _ hw _ (mem_closedBall_self R.radius.le) _ he',
      F.selected_star hi hδ hx he]
  rfl

theorem delay_zero (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    suffix (F.delay δ) i 0 0 = (D i).Jin δ := by
  have hx₀ : Stop.reflect X H.r 0 = 0 := (Stop.pos_arg X le_rfl).trans hx.zero
  have he := left_mem_Icc.mpr H.radius.le
  refine setIntegral_congr_fun measurableSet_Ici ?_
  intro t ht
  dsimp only
  rw [F.delay_eq hi hδ hx he ht,F.selected_star hi hδ hx he,F.zero_terminal hi hδ,
    F.zero_w hi hδ ht,F.frozen_eq hi hδ hx₀ ht,zero_mul,hx.zero,add_zero]
  rfl

theorem clock_full (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ C > 0, ∀ e ∈ Ioc 0 (H.r/2), ∀ i ∈ K,
      |suffix (F.delay δ) i 0 e - (D i).Jin δ| ≤ C*e := by
  have hh := (F.delay_decays hδ hx).suffix_jet 1
  obtain ⟨C,hC,hw⟩ := (hh.relax (b := 0) (fun _ hi => H.rate_le hi)).first_order H.right_zone
  refine ⟨C,hC,fun e he i hi => ?_⟩
  rw [← F.delay_zero hi hδ hx,← Real.norm_eq_abs]
  exact hw e he i hi

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
