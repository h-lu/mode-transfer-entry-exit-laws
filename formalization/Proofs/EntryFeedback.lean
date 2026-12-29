module

public import Statement
public import Proofs.EntryVary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates for each order of the entrance variation -/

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
namespace Walk
variable (F : H.Walk X)


private theorem linear_rate {ι E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ E] [CompleteSpace B]
    {S : Zone ι} {a : ι → ℝ} {f g : Field ι E} {φ : E → B}
    (h : Twin S k a f g) (hf : Bound S f) (hg : Bound S g) (hc : ContDiff ℝ ∞ φ) :
    Layer.Rate S a (fun i t e => Layer.linear φ f i t e - Layer.linear φ g i t e) :=
  (h.map hf hg (hc.fderiv_right (m := ∞) (by simp))).delta.value

theorem coupled_source (hδ : H.Tiny δ) (hb : BoundedStop X)
    (hw : Jet H.zone k 0 (F.slow δ)) (hy : Jet H.zone k H.rate (F.quick δ)) :
    Layer.Rate H.zone H.rate (fun i t e => (F.coupling δ i t e,F.source δ k i t e)) := by
  have h := F.inputs hb hw hy
  have hc : Layer.Rate H.zone H.rate (F.coupling δ) :=
    linear_rate h (F.data_bound hδ) (F.rest_bound hδ) R.force_cd
  have hg := h.remainder_rate (F.data_bound hδ) (F.rest_bound hδ) R.force_cd
  have hp : Layer.Rate H.zone 0 (external (n := n) (d := d) D X (k+1)) :=
    (((F.location_jet hb (k+1)).bound (k+1) le_rfl).pair
      (Layer.Rate.zero _ _)).pair (Layer.Rate.zero _ _)
  have hh := hc.apply hp
  rw [add_zero] at hh
  exact hc.pair (hh.add hg)

theorem fast_matrix (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ H.zone.params) (ht : 0 ≤ t)
    (y : Vec n) :
    ‖(Layer.linear R.force (F.data δ) i t e (0,y)).2 - (D i).A₀ (D i).a y‖ ≤
      tolerance H.M * ‖y‖ := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (F.interior hi hδ (param he) ht)
  have hm := (H.lin_error hi le_rfl (F.loc_mem i e t) (param he) h₁.le h₂.le).trans H.close
  rw [F.matrix_apply,← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem variation_bound (hi : i ∈ K) (hδ : H.Tiny δ) (hb : BoundedStop X)
    (he : e ∈ H.zone.params) (ht : 0 ≤ t)
    (hL : ‖Layer.linear R.force (F.data δ) i t e‖ ≤ L)
    (hC : ‖(F.coupling δ i t e,F.source δ k i t e)‖ ≤ C * Real.exp (r*t)) :
    let z := nth (k+1) (F.field δ) i t e
    let u := nth (k+1) (F.slow δ) i t e
    let v := nth (k+1) (F.quick δ) i t e
    ‖z.1‖ ≤ L*‖v‖ + Layer.cost C r t u ∧
    ‖z.2 - (D i).A₀ (D i).a v‖ ≤ tolerance H.M * ‖v‖ + Layer.cost C r t u := by
  let u := nth (k+1) (F.slow δ) i t e
  let v := nth (k+1) (F.quick δ) i t e
  let z := Layer.linear R.force (F.data δ) i t e (0,v)
  let p := F.coupling δ i t e ((0,u),0) + F.source δ k i t e
  rw [Prod.norm_def,max_le_iff] at hC
  have hz : ‖z.1‖ ≤ L*‖v‖ := by
    apply (norm_fst_le z).trans
    apply ((Layer.linear R.force (F.data δ) i t e).le_opNorm _).trans
    simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hL (norm_nonneg v)
  have hp : ‖p‖ ≤ Layer.cost C r t u := by
    have hh := (F.coupling δ i t e).le_opNorm ((0,u),0)
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg u),
      max_eq_left (norm_nonneg u)] at hh
    apply ((norm_add_le _ _).trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_right hC.1
      (norm_nonneg u))) hC.2)).trans
    exact le_of_eq (by unfold Layer.cost; ring)
  rw [F.field_split hb hi ht he]
  change ‖z.1 + p.1‖ ≤ L*‖v‖ + Layer.cost C r t u ∧
    ‖z.2 + p.2 - (D i).A₀ (D i).a v‖ ≤ tolerance H.M * ‖v‖ + Layer.cost C r t u
  rw [add_sub_right_comm]
  exact ⟨(norm_add_le _ _).trans (add_le_add hz ((norm_fst_le _).trans hp)),
    (norm_add_le _ _).trans (add_le_add (F.fast_matrix hi hδ he ht v) ((norm_snd_le _).trans hp))⟩

theorem higher (hδ : H.Tiny δ) (hb : BoundedStop X)
    (hw : Jet H.zone k 0 (F.slow δ)) (hy : Jet H.zone k H.rate (F.quick δ)) :
    Bound H.zone (nth (k+1) (F.slow δ)) ∧ Layer.Rate H.zone H.rate (nth (k+1) (F.quick δ)) := by
  have hh : Bound H.zone (Layer.linear R.force (F.data δ)) :=
    (F.data_bound hδ).map (R.force_cd.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨L,hL,hh⟩ := hh
  apply coupled_rates (A := fun i => (D i).A₀ (D i).a) H.damping H.Mpos hL.le
    (fun _ hi => H.rate_neg hi) (fun i hi => H.metric i hi)
  intro τ hτ
  obtain ⟨C,hC,h⟩ := F.coupled_source hδ hb hw hy τ hτ
  refine ⟨C,hC,fun i hi e he => ⟨F.w_jet_zero i δ e k,F.y_jet_zero i δ e k,?_,?_⟩⟩
  · exact fun t ht => ⟨_,F.w_jet i δ e t (k+1),
      (F.variation_bound hi hδ hb he ht (hh i hi t ht e he) (h i hi t ht e he)).1⟩
  exact fun t ht => ⟨_,F.y_jet i δ e t (k+1),
    (F.variation_bound hi hδ hb he ht (hh i hi t ht e he) (h i hi t ht e he)).2⟩

theorem jets (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k 0 (F.slow δ) ∧ Jet H.zone k H.rate (F.quick δ) := by
  induction k with
  | zero => exact ⟨Jet.start (F.slow_smooth δ) (F.slow_bound hδ).rate,
      Jet.start (F.quick_smooth δ) (F.quick_rate hδ)⟩
  | succ k ih =>
    have hh := F.higher hδ hb ih.1 ih.2
    exact ⟨ih.1.grow hh.1.rate,ih.2.grow hh.2⟩

theorem slow_jet_bound (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Bound H.zone (nth k (F.slow δ)) := by
  cases k with
  | zero => rw [nth_zero]; exact F.slow_bound hδ
  | succ k =>
    have hh := F.jets hδ hb k
    exact (F.higher hδ hb hh.1 hh.2).1

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
