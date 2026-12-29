module

public import Statement
public import Proofs.ReturnRoom

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The first physical sphere contact occurs before the exponential amplitude reaches one -/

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

structure Contact (R : Plant K D γ ρ) (X : ℝ → ℝ) (i : Vec q) (r M δ e χ z σ : ℝ)
    (W : ℝ → Vec d) (Y : ℝ → Vec n) (p x : ℝ) : Prop where
  ray : R.Ray X i r M δ e χ z σ W Y
  room : Room r M δ e ρ
  mark : (D i).Mark δ e z p
  range : x ∈ Icc (D i).u (D i).v
  amplitude : (D i).wave δ e z x ≤ r
  localHit : LocalHit Y δ (D i).u x

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem beam_lower (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    Ω t / 2 ≤ ‖R.beam (α₀ t,σ*Ω t)‖ := by
  have hu := h.branch.usable (h.place ht hw)
  rw [← R.radialTest_norm h.sign _ (wave_pos ..).le,R.radialTest_eq h.sign]
  exact (show Ω t/2 = Ω t*(1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left hu.low.le (wave_pos ..).le)

theorem find (hd : Room r M δ e ρ) (hp : (D i).Mark δ e z p) :
    ∃ x, R.Contact X i r M δ e χ z σ W Y p x := by
  have hs : Ω (D i).u ≤ δ/4 := h.start.trans (by linarith only [hd.pos,hd.tiny])
  have hv := h.side.u_mem
  have h₀ := h.inside hd hv hs
  have hr : r ∈ Icc (Ω (D i).u) (Ω p) :=
    ⟨hs.trans (by linarith only [hd.radius,hd.pos]),h.branch.width.trans_eq hp.wave.symm⟩
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hp.1.1
    ((h.ramp.wave_cont z).mono (domain hp.1)) hr
  have hi := domain hp.1 ht
  have he := h.fast_error hd hi ht'.le
  have hn := (h.beam_lower hi ht'.le).trans (norm_le_norm_sub_add _ (Y t))
  rw [norm_sub_rev] at hn
  have h₁ : δ ≤ ‖Y t‖ := by linarith only [hd.edge,he,hd.radius,ht',hn,hd.pos]
  obtain ⟨x,hx,hx',hx''⟩ := first_equality ht.1
    (h.actual.fast_cont.norm.mono (domain hi)) h₀ h₁
  have hx₀ := Ioc_subset_Icc_self hx
  exact ⟨x,h,hd,hp,domain hi hx₀,h.below hi ht'.le hx₀,hx.1,hx',hx''⟩

end Ray

namespace Contact
variable (h : R.Contact X i r M δ e χ z σ W Y p x)
include h

theorem earlier : x ∈ Ioc (D i).u (D i).v := ⟨h.localHit.1,h.range.2⟩

theorem tube (ht : t ∈ Icc (D i).u x) : (W t,Y t) ∈ (D i).nearby ρ := by
  apply h.ray.nearby h.room (Ray.domain h.range ht) (h.ray.below h.range h.amplitude ht)
  rcases ht.2.eq_or_lt with he|he
  · rw [he,h.localHit.2.1]
  exact (h.localHit.2.2 t ⟨ht.1,he⟩).le

theorem lower : δ/4 ≤ Ω x := by
  by_contra! hh
  exact (h.ray.inside h.room h.range hh.le).ne h.localHit.2.1

theorem frozen : R.Hit r M δ i p σ :=
  ⟨h.ray.branch.size,h.room.pos,by linarith only [h.room.pos,h.room.radius],
    h.ray.mem,h.mark.1,h.ray.sign⟩

end Contact
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

theorem Recognized.contact {Z : R.Forward id} (hz : Recognized Z i δ e)
    (h : R.Contact X i r M δ e χ z σ (Z.slow i δ e) (Z.fast i δ e) p x) :
    ∃ T, (D i).Hits δ e x ⟨Z.slow i δ e,Z.fast i δ e,T⟩ := by
  have hi := h.ray.mem
  have hu := h.ray.side.entry.au
  obtain ⟨T,hT⟩ := R.travels hi (hz.continue_motion hi h.range (fun _ ht => h.tube ht))
  refine ⟨T,hT,hz.enters hi,hu.trans h.localHit.1,h.localHit.2.1,fun t ht => ?_⟩
  rcases le_total t (D i).u with ha|ha
  · exact hz.inside t ⟨ht.1,ha⟩
  exact h.localHit.2.2 t ⟨ha,ht.2⟩

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
