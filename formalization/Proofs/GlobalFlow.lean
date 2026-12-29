module

public import Statement
public import Proofs.ODELibrary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth compact extensions and jointly smooth global trajectories -/

set_option synthInstance.maxHeartbeats 160000
namespace Flow
variable {E F Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {a b s t u : ℝ}

theorem extend [FiniteDimensional ℝ E] {K : Set E} {v : E → F}
    (hK : IsCompact K) (h : SmoothNear v K) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∃ C, LipschitzWith C g) ∧
    ∃ U, IsOpen U ∧ K ⊆ U ∧ EqOn g v U := by
  obtain ⟨W,hW,h₀,hd⟩ := h
  obtain ⟨V,hV,hV₀,hV',hV''⟩ := exists_open_between_and_isCompact_closure hK hW h₀
  obtain ⟨U,hU,hU₀,hU',_⟩ := exists_open_between_and_isCompact_closure hK hV hV₀
  obtain ⟨χ,hχ,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hV isClosed_closure hU'
  have hh : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hV'' (hs.subset.trans subset_closure)
  have hc : ContDiff ℝ ∞ (χ • v) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closure V
    · exact hχ.contDiffAt.smul (hd.contDiffAt (hW.mem_nhds (hV' hx)))
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    have h₂ : y ∉ Function.support χ := fun hy' => hy (subset_closure (hs.subset hy'))
    change χ y • v y = 0
    rw [Function.notMem_support.mp h₂,zero_smul]
  refine ⟨_,hc,ContDiff.lipschitzWith_of_hasCompactSupport hh.smul_right hc (by simp),
    U,hU,hU₀,?_⟩
  intro x hx
  change χ x • v x = v x
  rw [(h₁ x).mp (subset_closure hx),one_smul]

variable [CompleteSpace E] {v : E → E} {C : ℝ≥0}
    {Φ : ℝ → E → E}

structure Global (v : E → E) (Φ : ℝ → E → E) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry Φ)
  init : ∀ x, Φ 0 x = x
  ode : ∀ t x, HasDerivAt (fun r => Φ r x) (v (Φ t x)) t

theorem smooth_global (hv : LipschitzWith C v) (hd : ContDiff ℝ ∞ v)
    (hi : ∀ x, Φ 0 x = x) (hh : ∀ t x, HasDerivAt (fun r => Φ r x) (v (Φ t x)) t) :
    ContDiff ℝ ∞ (Function.uncurry Φ) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  let L := |t| + 1
  have hL : 0 < L := by unfold L; positivity
  have ht : t ∈ Ioo (-L) L := abs_lt.mp (lt_add_one _)
  have ha := neg_lt_zero.mpr hL
  let f : ℝ × E → E := fun z => v z.2
  have hf : ContDiffOn ℝ ∞ f univ := (hd.comp contDiff_snd).contDiffOn
  have h₀ (s) (_ : s ∈ Icc (-L) L) :
      HasDerivWithinAt (fun y => Φ y x) (f (0,Φ s x)) (Icc (-L) L) s :=
    (hh _ _).hasDerivWithinAt
  obtain ⟨sol⟩ := I41.exists_parametricODESolution ha.le hL.le isOpen_univ hf
    (lam₀ := 0) (x₀ := x) (u₀ := fun y => Φ y x) (fun _ _ => trivial) (hi x) h₀
  let H := fun z : ℝ × ℝ × E => sol.solMap z.2 (I41.clampIcc (-L) L (ha.le.trans hL.le) z.1)
  have hH : ContDiffAt ℝ ∞ H (t,0,x) := I41.parametricODESolution_joint_contDiffAt
    ha hL isOpen_univ hf (fun _ _ => trivial) (hi x) h₀ sol ht
  refine (hH.comp (t,x) (show ContDiffAt ℝ ∞ (fun p : ℝ × E => (p.1,(0:ℝ),p.2)) _ by
    fun_prop)).congr_of_eventuallyEq ?_
  have h₁ : Tendsto (fun p : ℝ × E => ((0:ℝ),p.2)) (𝓝 (t,x)) (𝓝 (0,x)) :=
    (continuousAt_const.prodMk_nhds continuousAt_snd)
  filter_upwards [h₁.eventually sol.solMap_zero,h₁.eventually sol.solMap_derivWithin,
    continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht)] with p hs hp hp'
  let B := fun s => H (s,0,p.2)
  have hb (s) (hs' : s ∈ Icc (-L) L) :
      HasDerivWithinAt B (v (B s)) (Icc (-L) L) s := by
    have he : I41.clampIcc (-L) L (ha.le.trans hL.le) s = ⟨s,hs'⟩ := by
      ext
      exact I41.clampIcc_of_mem _ hs'
    change HasDerivWithinAt B (v (sol.solMap (0,p.2) _)) _ s
    rw [he]
    exact hp _ ⟨s,hs'⟩
  have hinit : Φ 0 p.2 = B 0 := by
    have he : I41.clampIcc (-L) L (ha.le.trans hL.le) 0 = ⟨0,ha.le,hL.le⟩ := by
      ext
      exact I41.clampIcc_of_mem _ ⟨ha.le,hL.le⟩
    unfold B H
    rw [hi,he]
    exact (hs ha.le hL.le).symm
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => v) (s := fun _ => univ)
    (fun _ _ => hv.lipschitzOnWith) (show 0 ∈ Ioo (-L) L from ⟨ha,hL⟩)
    (fun _ _ => (hh _ _).continuousAt.continuousWithinAt) (fun _ _ => hh _ _)
    (fun _ _ => trivial) (fun _ h => (hb _ h).continuousWithinAt)
    (fun _ h => (hb _ (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
    (fun _ _ => trivial) hinit (Ioo_subset_Icc_self hp')


theorem global (hv : LipschitzWith C v) (hd : ContDiff ℝ ∞ v) :
    ∃ Φ, Global v Φ := by
  choose γ hγ using fun x => (exists_unique_global_solution hv x).exists
  let Φ := fun t x => γ x t
  have hi (x) : Φ 0 x = x := (hγ x).1
  have hh (t x) : HasDerivAt (fun r => Φ r x) (v (Φ t x)) t := (hγ x).2 t
  exact ⟨Φ,smooth_global hv hd hi hh,hi,hh⟩

end Flow
end ReturnLaws

