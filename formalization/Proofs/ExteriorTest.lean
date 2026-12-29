module

public import Statement
public import Proofs.ExteriorAxis
public import Proofs.WindowCoefficient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Open sign-invariant tests on the leading column -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {P : Vec n → Prop} {i₀ i₁ : Fin n} {ws : List (Window n)}

def Pass (P : Vec n → Prop) (A : Op n) : Prop :=
  Leader A (absc A) 0 ∧ ∀ v w, UnitLine A (absc A) v w → P v

theorem Pass.near (h : Pass P A) (ho : IsOpen {v | P v}) (hn : ∀ v, P v → P (-v)) :
    ∀ᶠ B in 𝓝 A, Pass P B := by
  obtain ⟨φ,hφ⟩ := test_at h.1
  have hf : ContinuousAt (fun B => (choose φ B).1) A := hφ.local_choice.1.continuousAt.fst
  have hu : {v | P v} ∈ 𝓝 (choose φ A).1 := ho.mem_nhds (h.2 _ _ hφ.selected.1)
  filter_upwards [tested_near hφ,hf.preimage_mem_nhds hu] with B hb he
  refine ⟨hb.1,?_⟩
  intro v w hv
  rcases hb.selected.1.alternatives hb.1 hv with h|h
  · rw [show v = _ from congrArg Prod.fst h]
    exact he
  rw [show v = _ from congrArg Prod.fst h]
  exact hn _ he

theorem Pass.back (h : Pass P (C • A)) (hc : 0 < C) : Pass P A := by
  have hl := leader_scale h.1 (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at hl
  exact ⟨hl,fun _ _ hu => h.2 _ _ (unit_scale hl hu hc)⟩

theorem Pass.forward (h : Pass P A) (hc : 0 < C) : Pass P (C • A) :=
  Pass.back (by rwa [inv_smul_smul₀ hc.ne']) (inv_pos.mpr hc)

def Shows (i : Fin n) (A : Op n) := Pass (fun v => coordinate i v ≠ 0) A

theorem Shows.near (h : Shows i₀ A) : ∀ᶠ B in 𝓝 A, Shows i₀ B :=
  Pass.near h (isOpen_ne_fun (coordinate i₀).continuous continuous_const)
    (fun v hv => by simpa using hv)

theorem Mark.shows (h : Mark i₀ A) : Shows i₀ A :=
  ⟨h.1,fun _ _ hu => (h.2 _ _ hu).1.ne⟩

theorem Route.readout (h : Route f η C s t ws) (hp : Exterior f s t ws p)
    (hs : Mark i₀ (f s)) (ht : Mark i₁ (f t)) :
    Factor ((compose f η p t ws s (axis i₀)) i₁) (productCap C ws * (2*2)) := by
  rw [h.entry hp]
  exact (h.factor hp).mul (((hs.2 _ _ (h.order.start hp)).2.1).mul
    (ht.2 _ _ (h.order.finish hp)).1)

end Window
end ReturnLaws
