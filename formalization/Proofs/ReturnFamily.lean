module

public import Statement
public import Proofs.ReturnReplacement
public import Proofs.TerminalIndependent
public import Proofs.MatchingQuotient
public import Proofs.CutAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The full uniform conjunction at fixed radius and weight -/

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

theorem _root_.ReturnLaws.Passage.MixedData.enlarge
    (h : P.MixedData X δ e χ C ξ) (he : 0 < e) (hc : 0 < C) (hm : C ≤ M)
    (hη : η ≤ ξ) : P.MixedData X δ e χ M η := by
  refine ⟨h.1,h.2.1,h.2.2.1.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),fun t ht => ?_⟩
  have hs := slack_mono he hη
  have hh := h.2.2.2 _ ht
  exact ⟨hh.1.trans hs,hh.2.trans (mul_le_mul hm hs (slack_pos ..).le (hc.le.trans hm))⟩

namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

variable {h₀ : Vec q → ℝ}
include Z

theorem fixed_return (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r)
    (h₀c : ContinuousOn h₀ K) (h₀m : ∀ i ∈ K, (D i).b < h₀ i ∧ h₀ i < (D i).v) :
    ReturnAt K D h₀ X δ χ := by
  have hu := hr.stop hx
  refine ⟨?_,fun _ hη => F.amp_subexp Z hr hx hδ hd ha hχ hη,
    fun _ hw => F.same_weight Z hr hx hδ hd ha hχ hw,
    fun ν' hf _ hw => F.same_rate Z hr hx hδ hd ha hχ ν' hf hw,
    fun _ hi _ hl hy => F.quotient Z hr hx hδ hd ha hχ hi hl hy,
    fun _ hs => F.through Z hr hx hδ hd hs,
    fun _ h₁c h₁m => F.no_return Z hr hx hδ hd ha hχ hb hsmall h₀c h₀m h₁c h₁m,
    fun β hβ => ?_⟩
  · obtain ⟨A,hA,η,hη,hm⟩ := F.mixed_data Z hr hx hδ hd ha hχ
    obtain ⟨C,⟨hu₀,hc⟩,hl⟩ := (((Gauge.linear_data hδ hu).and
      (F.decisions Z hr hx hδ hd ha hχ hb hsmall h₀c h₀m)).and (eventually_ge_atTop A)).exists
    obtain ⟨ξ,hξ,hf⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hη)).and hu₀).exists
    refine ⟨C,hA.trans_le hl,ξ,hξ.1,?_⟩
    filter_upwards [hf,hc,hm,Gauge.products hδ hu,ScaleLimit.pos] with e he hdec hmix hp hε i hi
    exact ⟨(he i hi).1,(he i hi).2,hp i hi,(hmix i hi).enlarge hε hA hl hξ.2.le,hdec i hi⟩
  have hh := F.leading_match Z hr hx hδ hd ha hχ hβ
  exact ⟨hh,F.replacement Z hr hx hδ hd ha hχ hb hsmall h₀c h₀m hh⟩

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
