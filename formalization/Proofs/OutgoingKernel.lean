module

public import Statement
public import Proofs.PerronSplit
public import Proofs.EntryIntegral
public import Proofs.ODELibrary
public import Proofs.HalfMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The stable Green operator on the compactified past -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Perron Metric
variable {n : ℕ} {A B : Op n} {t u v s C d : ℝ} {z : unitInterval}

abbrev Path (n : ℕ) := C(unitInterval, Vec n)

def fade (s : ℝ) : unitInterval :=
  ⟨Real.exp (-max s 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

@[simp] theorem fade_zero : fade 0 = 1 := by ext; simp [fade]

theorem fade_eq (hs : 0 ≤ s) : (fade s : ℝ) = Real.exp (-s) := by
  simp [fade,max_eq_left hs]

theorem fade_cont : Continuous fade := by unfold fade; fun_prop

theorem fade_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fade (s+t) = fade s * fade t := by
  apply Subtype.ext
  change (fade (s+t) : ℝ) = (fade s : ℝ) * (fade t : ℝ)
  rw [fade_eq (add_nonneg hs ht),fade_eq hs,fade_eq ht,neg_add,Real.exp_add]

def source (B : Op n) (g : Path n) (z : unitInterval) (s : ℝ) :=
  semi B s (g (z * fade s))

theorem source_cont (B : Op n) (g : Path n) (z : unitInterval) :
    Continuous (source B g z) :=
  (semi_cont B).clm_apply (g.continuous.comp (continuous_const.mul fade_cont))

theorem source_bound (g : Path n) (z : unitInterval) (h : ‖semi B s‖ ≤ C * Real.exp (-d*s)) :
    ‖source B g z s‖ ≤ C * ‖g‖ * Real.exp (-d*s) := by
  rw [mul_right_comm]
  apply ((semi B s).le_opNorm _).trans
  exact mul_le_mul h (g.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem source_int (h : Below B 0) (g : Path n) (z : unitInterval) :
    IntegrableOn (source B g z) (Ici 0) := by
  obtain ⟨C,_,d,hd,hb⟩ := stable_decay h
  exact Layer.integrable hd (source_cont B g z).continuousOn
    (fun _ hs => source_bound _ _ (hb _ hs))

def value (B : Op n) (g : Path n) (z : unitInterval) :=
  ∫ s in Ici (0:ℝ), source B g z s

theorem value_cont (h : Below B 0) (g : Path n) :
    Continuous (value B g) := by
  obtain ⟨C,_,d,hd,hb⟩ := stable_decay h
  exact continuous_of_dominated (F := source B g)
    (fun z => (source_cont B g z).aestronglyMeasurable)
    (fun z => (ae_restrict_mem measurableSet_Ici).mono fun s hs => source_bound g z (hb s hs))
    (Layer.exp_integrable hd 0 (C*‖g‖))
    (Eventually.of_forall fun s => (semi B s).continuous.comp
      (g.continuous.comp (continuous_id'.mul continuous_const)))

def solve (h : Below B 0) : Path n →L[ℝ] Path n := by
  let L : Path n →ₗ[ℝ] Path n :=
    { toFun := fun g => ⟨value B g,value_cont h g⟩
      map_add' := by
        intro f g
        ext1 z
        change value B (f+g) z = value B f z + value B g z
        rw [value,value,value,← integral_add (source_int h f z) (source_int h g z)]
        simp [source]
      map_smul' := by
        intro c g
        ext1 z
        change value B (c • g) z = c • value B g z
        simp [value,source,integral_smul] }
  apply LinearMap.mkContinuousOfExistsBound L
  obtain ⟨C,hC,d,hd,hb⟩ := stable_decay h
  refine ⟨C/d,fun g => ((L g).norm_le (by positivity)).mpr fun z => ?_⟩
  have hh := Layer.tail (f := source B g z) hd (a := 0)
    (fun _ hs => source_bound g z (hb _ hs))
  simpa only [mul_zero,Real.exp_zero,mul_one,mul_div_right_comm] using! hh

open Classical in
def green (B : Op n) : Path n →L[ℝ] Path n :=
  if h : Below B 0 then solve h else 0

theorem green_apply (h : Below B 0) (g : Path n) (z : unitInterval) :
    green B g z = value B g z := by
  rw [green,dite_eq_left h]
  rfl

def restrictPath (z : unitInterval) : Path n →L[ℝ] Path n :=
  ContinuousMap.compCLM ℝ (Vec n) ⟨fun t => z*t, continuous_const.mul continuous_id'⟩

@[simp] theorem restrict_apply (z : unitInterval) (g : Path n) (t : unitInterval) :
    restrictPath z g t = g (z*t) := rfl

theorem restrict_bound (z : unitInterval) (g : Path n) : ‖restrictPath z g‖ ≤ ‖g‖ :=
  ((restrictPath z g).norm_le (norm_nonneg _)).mpr fun _ => g.norm_coe_le_norm _

theorem restrict_green (h : Below B 0) (z : unitInterval) (g : Path n) :
    restrictPath z (green B g) = green B (restrictPath z g) := by
  ext1 t
  simp only [restrict_apply,green_apply h,value,source,mul_assoc]

end Outgoing
end ReturnLaws
