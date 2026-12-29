module

public import Statement
public import Proofs.AnalyticIVP
public import Proofs.FrequencyTwo

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Analytic dependence of the shifted evolution on the coefficient paths -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
local notation "J" => Icc (-2:ℝ) 5

abbrev Track := C(Icc (-2:ℝ) 5,ℂ)
abbrev SystemPath := C(Icc (-2:ℝ) 5,Planes →L[ℂ] Planes)

def trackId : Track := ⟨fun t => (t.val:ℂ),continuous_ofReal.comp continuous_subtype_val⟩

def trackVector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) :
    Track →L[ℂ] C(J,E) := by
  let T : Track →ₗ[ℂ] C(J,E) :=
    { toFun := fun A => ⟨fun s => A s • v,A.continuous.smul continuous_const⟩
      map_add' := fun A B => ContinuousMap.ext (fun s => add_smul (A s) (B s) v)
      map_smul' := fun c A => ContinuousMap.ext (fun s => smul_assoc c (A s) v) }
  refine T.mkContinuous ‖v‖ (fun A => (ContinuousMap.norm_le _ (by positivity)).mpr ?_)
  intro s
  change ‖A s • v‖ ≤ _
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (A.norm_coe_le_norm s) (norm_nonneg v)

def trackEntry (i : Fin 2) (v : Planes) : Track →L[ℂ] SystemPath :=
  trackVector (entry i v)

theorem trackEntry_at (i : Fin 2) (v : Planes) (A : Track) (s : J) :
    trackEntry i v A s = A s • entry i v := rfl

def shiftedPath (B C : Track) (p a : ℂ) : SystemPath :=
  trackEntry 1 (pair 1 0) B + trackEntry 0 (pair 0 1) C +
    trackEntry 1 (pair 0 1) (p • trackId - (I*a) • (1:Track))

theorem shiftedPath_apply (B C : Track) (p a : ℂ) (s : J) (y : Planes) :
    shiftedPath B C p a s y =
      pair (B s*y 1) ((p*s.val - I*a)*y 1 + C s*y 0) := by
  simp only [shiftedPath,ContinuousMap.add_apply,trackEntry_at,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  apply planes_ext <;> simp [entry,trackId]
  ring

def startS : J := ⟨-2,by constructor <;> norm_num⟩

def evolve (B C : Track) (p a : ℂ) :=
  Volterra.solve startS (shiftedPath B C p a) (pair 1 0)

theorem evolve_start (B C : Track) (p a : ℂ) : evolve B C p a (-2) = pair 1 0 :=
  Volterra.solve_start startS _ _

theorem evolve_deriv (B C : Track) (p a : ℂ) (ht : t ∈ J) :
    let Y := evolve B C p a
    HasDerivWithinAt Y (pair (B ⟨t,ht⟩ * Y t 1)
      ((p*t-I*a)*Y t 1 + C ⟨t,ht⟩ * Y t 0)) J t := by
  have h := Volterra.solve_deriv startS (shiftedPath B C p a) (pair 1 0) ht
  rw [shiftedPath_apply] at h
  exact h

theorem evolve_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}
    {B C : E → Track} {p a : E → ℂ} (hB : ContDiffAt ℂ ∞ B y) (hC : ContDiffAt ℂ ∞ C y)
    (hp : ContDiffAt ℂ ∞ p y) (ha : ContDiffAt ℂ ∞ a y) (t : ℝ) :
    ContDiffAt ℂ ∞ (fun x => evolve (B x) (C x) (p x) (a x) t) y := by
  apply Volterra.smooth (A := fun x => shiftedPath (B x) (C x) (p x) (a x))
  unfold shiftedPath
  fun_prop

def tracks (B C : Track) (D : Oscillator) :=
  ∀ s : J, B s = D.B s.val ∧ C s = D.C s.val

theorem Slice.tracks (h : D.Slice M) : ∃ B C, Oscillator.tracks B C D :=
  ⟨⟨_,continuousOn_iff_continuous_domRestrict.mp h.1⟩,
   ⟨_,continuousOn_iff_continuous_domRestrict.mp h.2.1⟩,fun _ => ⟨rfl,rfl⟩⟩

def OnLine (D : Oscillator) (p a : ℂ) (Y : ℝ → Planes) :=
  Y (-2) = pair 1 0 ∧ ∀ s ∈ J, HasDerivWithinAt Y
    (pair (D.B s * Y s 1) ((p*s - I*a)*Y s 1 + D.C s * Y s 0)) J s

variable {p a : ℂ} {Y : ℝ → Planes} {B C : Track}

theorem tracks.onLine (h : tracks B C D) (p a : ℂ) :
    D.OnLine p a (evolve B C p a) := by
  refine ⟨evolve_start B C p a,fun t ht => ?_⟩
  have hh := evolve_deriv B C p a ht
  dsimp only at hh
  rw [(h ⟨t,ht⟩).1,(h ⟨t,ht⟩).2] at hh
  exact hh

theorem tracks.unique (h : tracks B C D) (hY : D.OnLine p a Y) :
    EqOn (evolve B C p a) Y J := by
  let A := shiftedPath B C p a
  let R := fun t : ℝ => (A (projIcc (-2) 5 (by norm_num) t)).restrictScalars ℝ
  have hc : Continuous R := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp
    (A.continuous.comp continuous_projIcc)
  have hi (Z) (hz : D.OnLine p a Z) (t) (ht : t ∈ J) :
      HasDerivWithinAt Z (R t (Z t)) J t := by
    change HasDerivWithinAt Z (A _ (Z t)) J t
    unfold A
    rw [projIcc_of_mem _ ht,shiftedPath_apply,
      (h ⟨t,ht⟩).1,(h ⟨t,ht⟩).2]
    exact hz.2 t ht
  have hw := h.onLine p a
  exact Volterra.unique hc.continuousOn (show (-2:ℝ) ∈ J by constructor <;> norm_num)
    (hw.1.trans hY.1.symm) (hi _ hw) (hi _ hY)

theorem Slice.onLine (h : D.Slice M) (he : 0 < e) (ν : ℝ) :
    D.OnLine (1/e) ((1/e)*ν) (fun s => D.shifted e ν (s-1)) := by
  obtain ⟨h₀,hd⟩ := h.shiftedODE he ν
  refine ⟨by norm_num; exact h₀,?_⟩
  have hm : MapsTo (fun t => t-1) J (Icc (-3:ℝ) 4) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht
  have hh := (hd _ (hm ht)).scomp t ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt hm
  rw [one_smul] at hh
  convert hh using 1
  · rfl
  simp only [z,ofReal_sub,ofReal_one,sub_add_cancel]
  congr 3
  ring

end Oscillator
end ReturnLaws
