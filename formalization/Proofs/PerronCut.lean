module

public import Statement
public import Proofs.PerronWeight
public import Proofs.PassagePlant
public import Proofs.SmoothDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Small global nonlinearities after rescaling the contact neighborhood -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem partial_cd {m l : ℕ∞ω} {f : Y → E → F}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hl : l+1 ≤ m) :
    ContDiff ℝ l (Function.uncurry (fun y => fderiv ℝ (f y))) := by
  have hd : ContDiff ℝ m (Function.uncurry (fun z : Y × E => f z.1)) :=
    hf.comp (f := fun z : (Y × E) × E => (z.1.1,z.2)) (by fun_prop)
  exact hd.fderiv contDiff_snd hl

theorem partial_norm {f : Y → E → F} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    Continuous (fun z : Y × E => ‖iteratedFDeriv ℝ j (f z.1) z.2‖) := by
  induction j generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using! hf.continuous.norm
  | succ i ih =>
    simpa only [norm_iteratedFDeriv_fderiv] using
      ih (f := fun y => fderiv ℝ (f y)) (partial_cd hf (by simp))

def radial (f : E → F) (r : ℝ) (z : E) :=
  ∫ u in (0:ℝ)..1, fderiv ℝ f ((u*r) • z) z

theorem radial_cd {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (radial f)) := by
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [contDiff_iff_contDiffAt]
  intro y
  apply smooth_average (a := 0) (b := 1)
    (F := fun z : ℝ × E => fun u => fderiv ℝ f ((u*z.1) • z.2) z.2)
  intro t _
  exact ((hg.comp (f := fun z : (ℝ × E) × ℝ => (z.2*z.1.1) • z.1.2)
    (by fun_prop)).clm_apply contDiff_fst.snd).contDiffAt

variable [CompleteSpace F]
theorem radial_eq {f : E → F} (hf : ContDiff ℝ ∞ f) (r : ℝ) (z : E) :
    r • radial f r z = f (r • z) - f 0 := by
  rw [radial,← intervalIntegral.integral_smul]
  have hd (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => f ((s*r) • z)) (r • fderiv ℝ f ((u*r) • z) z) u := by
    have hh : HasDerivAt (fun s => s*r) r u := by simpa using (hasDerivAt_id' u).mul_const r
    simpa only [map_smul] using! ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hh.smul_const z))
  have hc : Continuous (fun u => r • fderiv ℝ f ((u*r) • z) z) :=
    (((hf.continuous_fderiv (by simp)).comp
      (f := fun u => (u*r) • z) (by fun_prop)).clm_apply continuous_const).const_smul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    one_mul,zero_mul,zero_smul]


omit [CompleteSpace F] in
theorem small_on_support {p : ℝ → E → F} {χ : E → ℝ} (hc : HasCompactSupport χ)
    (hs : ∀ r, tsupport (p r) ⊆ tsupport χ)
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (hz : p 0 = 0) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (p r) x‖ ≤ ε := by
  have hi : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j ∈ Iic k, ∀ x ∈ tsupport χ,
      ‖iteratedFDeriv ℝ j (p r) x‖ ≤ ε := by
    apply (eventually_all_finite (finite_Iic k)).mpr
    intro j _
    apply (show IsCompact (tsupport χ) from hc).eventually_forall_of_forall_eventually
    intro x _
    exact ((partial_norm hp j).continuousAt.eventually
      (gt_mem_nhds (by simpa only [hz,iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using hε :
        ‖iteratedFDeriv ℝ j (p 0) x‖ < ε))).mono fun _ h => le_of_lt h
  filter_upwards [hi] with r hr j hj x
  by_cases h : x ∈ tsupport χ
  · exact hr j hj x h
  have hv : iteratedFDeriv ℝ j (p r) x = 0 := by
    by_contra hn
    exact h (hs r (support_iteratedFDeriv_subset j hn))
  rw [hv,norm_zero]
  exact hε.le

structure Tiny (f : E → F) (k : ℕ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ ε

variable [FiniteDimensional ℝ E]

theorem cutoff {f : E → F} (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0)
    (hε : 0 < ε) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ R : E → F, Tiny R k ε ∧
      (∀ᶠ z in 𝓝 (0:E), r • R z = f (r • z)) ∧
      ∀ z, f (r • z) = 0 → R z = 0 := by
  obtain ⟨χ,hχ,hc,U,hu,hu₀,_,he⟩ := Passage.supported_extend (f := fun _ : E => (1:ℝ))
    (isCompact_singleton (x := 0)) isOpen_univ (subset_univ _) contDiffOn_const
  let p := fun r => χ • radial f r
  have hp : ContDiff ℝ ∞ (Function.uncurry p) := (hχ.comp contDiff_snd).smul (radial_cd hf)
  have hs r : tsupport (p r) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    change χ x • radial f r x ≠ 0 at hx
    exact fun h => hx (by rw [show χ x = 0 from h,zero_smul])
  have hz' : p 0 = 0 := by
    ext x
    simp [p,radial,hd]
  obtain ⟨r,hr,ht⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0).and
      ((small_on_support hc hs hp hz' hε k).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,p r,⟨hp.comp (f := fun x => (r,x)) (by fun_prop),ht⟩,?_,?_⟩
  · filter_upwards [hu.mem_nhds (hu₀ (mem_singleton 0))] with x hx
    change r • χ x • radial f r x = _
    rw [show χ x = 1 from he hx,one_smul,radial_eq hf,hz,sub_zero]
  intro x h
  have ht' : r • radial f r x = 0 := by rw [radial_eq hf,h,hz,sub_zero]
  exact (show χ x • radial f r x = 0 by rw [(smul_eq_zero.mp ht').resolve_left
    (ne_of_gt hr),smul_zero])


section
variable {G Z : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : G → Z}

theorem Tiny.value (h : Tiny p k ε) (x : G) : ‖p x‖ ≤ ε := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le _) x

theorem Tiny.lip (h : Tiny p k ε) (hk : 1 ≤ k) (x y) :
    ‖p x - p y‖ ≤ ε*‖x-y‖ := by
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z) _ (mem_univ y) (mem_univ x)
  exact fun z _ => by simpa only [norm_iteratedFDeriv_one] using h.bound 1 hk z

theorem Tiny.comp (h : Tiny p k ε) {u : Y → G}
    (hu : ContDiff ℝ k u) (hd : ∀ j, 1 ≤ j → j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ D^j)
    (hj : j ≤ k) (x : Y) :
    ‖iteratedFDeriv ℝ j (p ∘ u) x‖ ≤ j.factorial * ε * D^j :=
  norm_iteratedFDeriv_comp_le (h.smooth.of_le (by simp)) hu (by exact_mod_cast hj)
    x (fun i hi => h.bound i (hi.trans hj) _) (fun i hi hi' => hd i hi (hi'.trans hj) x)

end
end Perron
end ReturnLaws
