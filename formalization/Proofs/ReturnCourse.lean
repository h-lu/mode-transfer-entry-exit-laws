module

public import Statement
public import Proofs.ReturnStart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Applying the comparison uniformly to the solution selected by the entry law -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

structure Course (Z : R.Forward id) (X : ℝ → ℝ) (i : Vec q) (r M δ e χ : ℝ) : Prop where
  entry : Recognized Z i δ e
  expn : (D i).Expansion X δ e M
  star : (D i).star X δ e ∈ closedBall (D i).w₀ ρ
  zero : (D i).amp δ e χ = 0 → (D i).Excludes δ e (D i).v
  ray : (D i).amp δ e χ ≠ 0 →
    R.Ray X i r M δ e χ (costReal e ((D i).amp δ e χ)) (sgn ((D i).amp δ e χ))
      (Z.slow i δ e) (Z.fast i δ e)

include Z in
theorem courses (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r) :
    ∀ᶠ M in atTop, Small fun e => ∀ i ∈ K, Course Z X i r M δ e χ := by
  obtain ⟨C,_,ξ,hξ,hc⟩ := F.mixed_data Z hr hx hδ hd ha hχ
  obtain ⟨η,hη,hu⟩ := (ScaleLimit.pos.and (F.boxes Z hr hx hδ hd ha hχ)).exists
  obtain ⟨N,hN⟩ := hu.exists
  have hg : 0 < γ/4 := by have := R.base.pos; positivity
  have hs := hr.stop hx
  filter_upwards [hb.branch,R.bounds,R.geometry ha,Gauge.propagation hδ hs ha,
    Gauge.expansion hδ hs,eventually_ge_atTop (N+1)] with M hbr hm hgeom hpr hex hn
  filter_upwards [hc,hN,F.selected_incoming Z hr hx hδ hd,
    F.amp_subexp Z hr hx hδ hd ha hχ hg,R.base.norms hg,
    hpr,hex,Ioo_mem_nhdsGT H.radius,ScaleLimit.mul_small M one_pos,
    small_square hξ C,small_square hξ 1,small_square (half_pos R.base.pos) 1,
    slack_small hη 1 hδ.1] with e hmix hbox hin hsub hra hp he he' ht h₁ h₂ h₃ h₄ i hi
  have hstart := hbox i hi
  have hy := hin i hi
  have hx' := he i hi
  have hw : (D i).star X δ e ∈ closedBall (D i).w₀ ρ := by
    rw [F.selected_star hi hδ hs (Ioo_subset_Icc_self he')]
    exact F.terminal_near hi hδ (by rw [abs_of_pos he'.1]; exact he'.2.le)
  have hn' : e ∈ Icc (-ρ) ρ := ⟨(neg_nonpos.mpr R.radius.le).trans he'.1.le, he'.2.le.trans H.sub⟩
  rw [one_mul] at h₃ h₄
  refine ⟨hy,hx',hw,hy.zero hstart h₄,fun hz => ?_⟩
  have hj := hy.connect hstart hz
  have hfin (t) (ht : t ∈ Icc (D i).u (D i).v) := ((ha i hi).entry.finish ht).1
  exact ⟨hi,hbr,hm,hgeom i hi,hp i hi,hx'.small,ht.le,
    (R.lin_cont hi hw hn').mono (fun t => hfin t),
    fun _ hu => R.linear_eq hi (hfin _ hu) hw hn',fun _ hu => hx'.change _ (hfin _ hu),
    Z.segment i δ _ _ he'.1,hstart.extends_reference,
    fun _ hu => hstart.thin (hmix i hi) hn h₁ h₂ hu,hj.1,sgn_abs hz,hj.2,
    (Admissible_start (ha i hi) (hra _ hi) he'.1 hz (hsub _ hi).1).trans h₃⟩

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
