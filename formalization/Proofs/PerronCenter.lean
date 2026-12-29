module

public import Statement
public import Proofs.PerronChart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A finite-order center graph for the original local vector field -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}

structure Center (A : Op n) (w : Row n) (f : Space n → Vec n)
    (k : ℕ) (V : Data → Vec n) : Prop where
  smooth : ContDiff ℝ k V
  axis : ∀ x, V (x,0) = 0
  proj : ∀ z, w (V z) = z.2
  invariant : ∀ᶠ z in 𝓝 (0:Data),
    fderiv ℝ V z ((z.1.2,0),w (f (z.1,V z))) = A (V z) + f (z.1,V z)

namespace Scheme
variable (F : Scheme n)

def original (r : ℝ) (z : Data) := r • F.graph (r⁻¹ • z)

theorem original_cd (r : ℝ) (hj : j+1 ≤ F.k) : ContDiff ℝ j (F.original r) :=
  ((F.graph_cd hj).comp (f := fun z => r⁻¹ • z) (by fun_prop)).const_smul r

theorem original_deriv (hk : 2 ≤ F.k) (r : ℝ) (z y : Data) :
    fderiv ℝ (F.original r) z y = r • fderiv ℝ F.graph (r⁻¹ • z) (r⁻¹ • y) := by
  have hd : Differentiable ℝ F.graph := (F.graph_cd (j := 1) hk).differentiable (by simp)
  have ht := ((hd (r⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r⁻¹)).const_smul r
  have h' : fderiv ℝ (F.original r) z = r • (fderiv ℝ F.graph (r⁻¹ • z)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ Data) := ht.fderiv
  rw [h']
  rfl

theorem center_original {f : Space n → Vec n} (hj : j+1 ≤ F.k) (hk : 2 ≤ F.k)
    (hr : 0 < r) (hz : ∀ x, F.R (x,0) = 0)
    (he : ∀ᶠ y in 𝓝 (0:Space n), r • F.R y = f (r • y)) :
    Center F.H.A F.H.w f j (F.original r) := by
  refine ⟨F.original_cd _ hj,?_,?_,?_⟩
  · intro x
    rw [original,Prod.smul_mk,smul_zero,F.vanish hz,smul_zero]
  · intro z
    rw [original,map_smul,F.center,Prod.smul_snd,smul_inv_smul₀ hr.ne']
  have ht : Tendsto (fun z : Data => (r⁻¹ • z.1,F.graph (r⁻¹ • z)))
      (𝓝 0) (𝓝 (0:Space n)) := by
    have hc := (F.graph_cd hj).continuous
    have hu : Continuous (fun z : Data => (r⁻¹ • z.1,F.graph (r⁻¹ • z))) := by fun_prop
    simpa only [Prod.fst_zero,smul_zero,show F.graph 0 = 0 from F.vanish hz 0,Prod.mk_zero_zero]
      using hu.tendsto 0
  filter_upwards [ht.eventually he] with z h
  have hi : f (z.1,F.original r z) = r • F.R ((r⁻¹ • z).1,F.graph (r⁻¹ • z)) := by
    rw [Prod.smul_fst,h,Prod.smul_mk,smul_inv_smul₀ hr.ne']
    rfl
  have hu : r⁻¹ • ((z.1.2,(0:ℝ)),F.H.w (f (z.1,F.original r z))) =
      (((r⁻¹ • z).1.2,(0:ℝ)),F.H.w (F.R ((r⁻¹ • z).1,F.graph (r⁻¹ • z)))) := by
    rw [hi,map_smul F.H.w r]
    simp only [Prod.smul_mk,smul_zero,inv_smul_smul₀ hr.ne']
    rfl
  rw [original_deriv F hk,hu,F.invariant hk,smul_add,hi,original,map_smul F.H.A]

end Scheme


theorem Split.center_graph (H : Split n) {f : Space n → Vec n}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f (x,0) = 0) (hd : fderiv ℝ f 0 = 0)
    (j : ℕ) : ∃ V, Center H.A H.w f j V := by
  obtain ⟨ν,C,h⟩ := H.margin (by omega : 1 ≤ j+2)
  have hp := h.gain_pos
  let ε := 1/(2*gain ν C*((j+2).factorial:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,R,ht,he',hR⟩ := cutoff hf (hz 0) hd he (j+2)
  have hu : gain ν C * ((j+2).factorial * ε) ≤ 1/2 := by
    unfold ε
    apply le_of_eq
    have ha : 0 < ((j+2).factorial:ℝ) := by positivity
    field_simp
  let F : Scheme n := ⟨H,j+2,ν,C,ε,R,h,he,ht,hu⟩
  have hf' (x : ℝ × ℝ) : R (x,0) = 0 := hR _ (by rw [Prod.smul_mk,smul_zero,hz])
  exact ⟨F.original r,F.center_original (show j+1 ≤ j+2 by omega) (show 2 ≤ j+2 by omega)
    hr hf' he'⟩

end Perron
end ReturnLaws
