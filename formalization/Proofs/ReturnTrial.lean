module

public import Statement
public import Proofs.ReturnAccuracy
public import Proofs.ReturnExclusion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A uniform comparison up to first hit without lower bounds on the true amplitude -/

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

structure Trial (Z : R.Forward id) (X : ℝ → ℝ) (i : Vec q) (r M δ e χ : ℝ) : Prop
    extends Course Z X i r M δ e χ where
  room : Room r M δ e ρ
  pressure : Plant.pressure M δ * e < δ^2/(64*M)
  origin : R.History X i M δ e (Z.slow i δ e) (Z.fast i δ e)
  primitives : ∀ σ, |σ| = 1 → R.PrimitiveBounds r M σ
  clock : ∀ s ∈ Icc (D i).a (D i).v, |(D i).k₀ s| ≤ M

include Z in
theorem trials (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r) :
    ∀ᶠ M in atTop, Small fun e => ∀ i ∈ K, Trial Z X i r M δ e χ := by
  obtain ⟨l₀,hs⟩ := R.base.short hx
  obtain ⟨C,hC,ξ,hξ,hh⟩ := F.through Z hr hx hδ hd hs
  filter_upwards [F.courses Z hr hx hδ hd ha hχ hb,eventually_ge_atTop C,hb.primitives,
    R.bounds,R.clock_bound] with M hM hc hp hf hk
  have hm := hf.pos
  have hδ' := hδ.1
  filter_upwards [hM,hh,small_square hξ C,room M hδ.1 (hδ.2.1.trans_le H.sub) hsmall,
    ScaleLimit.mul_small (Plant.pressure M δ) (by positivity : 0 < δ^2/(64*M))]
    with e he hg hu hv hw i hi
  exact ⟨he _ hi,hv,hw,(he i hi).history hi hf (hs _ hi) (hg _ hi) hc hu,hp,hk i hi⟩

namespace Trial
variable {Z : R.Forward id} (h : Trial Z X i r M δ e χ)
include h

theorem law {A rt : ℝ} {extra : ℝ → Prop}
    (ha : (D i).amp δ e χ ≠ 0) (hp : (D i).Mark δ e (costReal e ((D i).amp δ e χ)) p)
    (hA : A ≠ 0) (hs : (D i).Mark δ e (costReal e A) s)
    (hi : sgn A = sgn ((D i).amp δ e χ)) (ho : extra s)
    (hr : e ≤ rt) (hz : |costReal e A-costReal e ((D i).amp δ e χ)| ≤ L*(e*rt))
    (hl : L*rt ≤ 1) (hc : accuracyCost M δ L ≤ C) :
    (D i).HitLaw δ e (fun t => A * (D i).carry δ t) (e*rt) rt C extra := by
  have hy := h.ray ha
  obtain ⟨x,hh⟩ := hy.find h.room hp
  obtain ⟨T,hT⟩ := h.entry.contact hh
  refine ⟨s,(join_iff_mark hA).mpr hs,
    fun t ht => hy.ramp.unique_mark hs ((join_iff_mark hA).mp ht),ho,
    x,hh.earlier,_,hT,hh.outward h.pressure,?_⟩
  have hu : R.Aim X i r M δ e χ (costReal e ((D i).amp δ e χ)) (sgn ((D i).amp δ e χ))
      (Z.slow i δ e) (Z.fast i δ e) p x s := by
    refine ⟨hh,hs.1,?_⟩
    rw [hs.2]
    exact hz.trans ((mul_left_comm ..).trans_le (mul_le_of_le_one_right hy.step.1.le hl))
  rw [sgn_pos_factor (carry_strict ..),hi]
  exact hu.accuracy h.origin (h.primitives _ hy.sign) (h.clock _ hu.site) hT.1 hr
    (by rw [hs.2]; exact hz) hc

end Trial

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
