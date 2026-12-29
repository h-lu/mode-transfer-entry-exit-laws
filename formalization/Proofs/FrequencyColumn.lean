module

public import Statement
public import Proofs.FrequencyDomain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Complex columns and the physical shifted trajectory -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}

def entry (i : Fin 2) (v : Planes) : Planes →L[ℂ] Planes :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).smulRight v

def generator (D : Oscillator) (p w s : ℂ) : Planes →L[ℂ] Planes :=
  D.B s • entry 1 (pair 1 0) + D.C s • entry 0 (pair 0 1) +
    ((s-w)*p) • entry 1 (pair 0 1)

theorem generator_apply (D : Oscillator) (p w s : ℂ) (v : Planes) :
    D.generator p w s v =
      pair (D.B s * v 1) ((s-w)*p * v 1 + D.C s * v 0) := by
  apply planes_ext <;> simp [generator,entry]
  ring

theorem generator_diff {U : Set ℂ} (hB : DifferentiableOn ℂ D.B U)
    (hC : DifferentiableOn ℂ D.C U) (p w : ℂ) : DifferentiableOn ℂ (D.generator p w) U := by
  unfold generator
  fun_prop

def Column (D : Oscillator) (e ν : ℝ) (Y : ℂ → Planes) :=
  ∀ s ∈ zone, HasDerivAt Y (D.generator (1/e) (I*ν) s (Y s)) s

theorem HolomorphicOnZone.column (h : D.HolomorphicOnZone) (e ν : ℝ) {s : ℂ}
    (hs : s ∈ zone) (v : Planes) : ∃ Y, Y s = v ∧ D.Column e ν Y := by
  obtain ⟨U,ho,hU,hB,hC⟩ := h
  exact Holomorphic.compact_IVP zone_compact zone_convex ho hU hs
    (generator_diff hB hC (1/e) (I*ν)) v

variable {Y Z : ℂ → Planes}

theorem Column.combine (hy : D.Column e ν Y) (hz : D.Column e ν Z) (p q : ℂ) :
    D.Column e ν (fun s => p • Y s + q • Z s) := by
  intro s hs
  rw [map_add,map_smul,map_smul]
  exact ((hy _ hs).const_smul p).fun_add ((hz _ hs).const_smul q)

theorem Column.real (hy : D.Column e ν Y) (hx : x ∈ Icc (-3:ℝ) 4) :
    HasDerivAt (fun t : ℝ => Y (t+1)) (D.generator (1/e) (I*ν) (x+1) (Y (x+1))) x := by
  have hs : (x:ℂ)+1 ∈ zone := by
    rw [← ofReal_one,← ofReal_add]
    exact zone_real (by constructor <;> linarith [hx.1,hx.2])
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)+1) 1 x := by
    simpa only [ofRealCLM_apply,ofReal_one] using (ofRealCLM.hasDerivAt (x := x)).add_const 1
  have hd := (hy _ hs).scomp x ht
  rw [one_smul] at hd
  exact hd

theorem Column.unique_real (hy : D.Column e ν Y) (h : D.JetBound M)
    (he : 0 < e) (h₀ : Y (-2) = pair 1 0) :
    EqOn (fun t : ℝ => Y (t+1)) (D.shifted e ν) (Icc (-3) 4) := by
  let A := fun t : ℝ => (D.generator (1/e) (I*ν) (t+1)).restrictScalars ℝ
  have hc : ContinuousOn A (Icc (-3) 4) := by
    obtain ⟨U,_,hU,hB,hC⟩ := h.1
    have hm : MapsTo (fun t : ℝ => (t:ℂ)+1) (Icc (-3) 4) U := by
      intro t ht
      apply hU
      dsimp only
      rw [← ofReal_one,← ofReal_add]
      exact zone_real (by constructor <;> linarith [ht.1,ht.2])
    exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
      ((generator_diff hB hC (1/e) (I*ν)).continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn hm)
  have hh := h.slice.shiftedODE he ν
  apply Volterra.unique hc (show (-3:ℝ) ∈ Icc (-3) 4 by norm_num) _
    (fun _ ht => (hy.real ht).hasDerivWithinAt)
  · intro t ht
    convert hh.2 t ht using 1
    change D.generator (1/e) (I*ν) _ _ = _
    rw [generator_apply,z,mul_one_div]
  · rw [hh.1]
    norm_num [h₀]

theorem Column.path (hy : D.Column e ν Y) (a b : ℂ) (ht : a+t*b ∈ zone) :
    HasDerivAt (fun t : ℝ => Y (a+t*b) 0)
      (b * D.B (a+t*b) * Y (a+t*b) 1) t ∧
    HasDerivAt (fun t : ℝ => Y (a+t*b) 1)
      (b * ((a+t*b-I*ν)/e * Y (a+t*b) 1 + D.C (a+t*b) * Y (a+t*b) 0)) t := by
  have ht' : HasDerivAt (fun r : ℝ => a + r*b) b t := by
    simpa only [ofRealCLM_apply,ofReal_one,one_mul] using
      ((ofRealCLM.hasDerivAt (x := t)).mul_const b).const_add a
  have hd := (hy _ ht).scomp t ht'
  rw [generator_apply,mul_one_div] at hd
  have h (i : Fin 2) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp_hasDerivAt t hd
  have h₀ := h 0
  have h₁ := h 1
  rw [PiLp.proj_apply,PiLp.smul_apply,pair_fst,smul_eq_mul,← mul_assoc] at h₀
  rw [PiLp.proj_apply,PiLp.smul_apply,pair_snd,smul_eq_mul] at h₁
  exact ⟨h₀,h₁⟩

end Oscillator
end ReturnLaws
