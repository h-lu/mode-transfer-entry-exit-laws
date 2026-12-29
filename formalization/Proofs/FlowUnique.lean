module

public import Statement
public import Proofs.FlowSolver

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniqueness relative to a path inside the region where the field agrees -/

set_option synthInstance.maxHeartbeats 160000
namespace Flow
variable {E F Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {a b s t u : ℝ}

theorem ivp_unique {v : ℝ → E → E} {f g : ℝ → E} {C : ℝ≥0}
    (hv : ∀ t, LipschitzWith C (v t)) (h₀ : f a = g a)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (v t (f t)) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (v t (g t)) t) : f b = g b := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hf hg
    exact ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => univ)
      (fun t _ => (hv t).lipschitzOnWith)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
      h₀ (right_mem_Icc.mpr h)
  rw [uIcc_of_ge h] at hf hg
  exact ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ => univ)
    (fun t _ => (hv t).lipschitzOnWith)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    h₀ (left_mem_Icc.mpr h)

namespace Solver
variable {v : Λ → ℝ → E → E} {S : Solver v} {p : Λ} {x : E} {f g : ℝ → E} {I : Set ℝ}

theorem unique (S : Solver v) (hI : I.OrdConnected) (ha : a ∈ I) (h₀ : f a = g a)
    (hf : ∀ t ∈ I, HasDerivAt f (v p t (f t)) t)
    (hg : ∀ t ∈ I, HasDerivAt g (S.field p t (g t)) t)
    (hu : ∀ t ∈ I, (p,t,g t) ∈ S.U) : EqOn f g I := by
  obtain ⟨_,hl⟩ := S.lip
  have h (x) (hx : x ∈ I) : ∀ᶠ y in 𝓝[I] x, (f x = g x ↔ f y = g y) := by
    by_cases he : f x = g x
    · have hc : ContinuousAt (fun y => (p,y,f y)) x :=
        continuousAt_const.prodMk_nhds (continuousAt_id.prodMk_nhds (hf x hx).continuousAt)
      have ht := hc.eventually (S.opened.eventually_mem
        (show (p,x,f x) ∈ S.U by rw [he]; exact hu x hx))
      obtain ⟨l,r,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds hx'.1 hx'.2)] with y hy hy'
      have h₁ := hI.uIcc_subset hx hy
      have h₂ := ordConnected_Ioo.uIcc_subset hx' hy'
      refine iff_of_true he (ivp_unique (hl p) he ?_ (fun t ht => hg t (h₁ ht)))
      intro t ht
      rw [S.agrees _ _ _ (hsub (h₂ ht))]
      exact hf _ (h₁ ht)
    have hh := ((hf x hx).continuousAt.sub (hg x hx).continuousAt).eventually_ne
      (sub_ne_zero.mpr he)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy
    exact iff_of_false he (sub_ne_zero.mp hy)
  intro b hb
  exact (hI.isPreconnected.induction₂ (fun x y => f x = g x ↔ f y = g y) h
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ha hb).mp h₀


def Valid (S : Solver v) (p : Λ) (a : ℝ) (x : E) (b : ℝ) : Prop :=
  ∀ t ∈ uIcc a b, (p,t,S.run p a x t) ∈ S.U

theorem Valid.mono (h : S.Valid p a x b) (ht : t ∈ uIcc a b) : S.Valid p a x t :=
  fun _ hs => h _ (uIcc_subset_uIcc left_mem_uIcc ht hs)

theorem Valid.deriv (h : S.Valid p a x b) (ht : t ∈ uIcc a b) :
    HasDerivAt (S.run p a x) (v p t (S.run p a x t)) t := by
  rw [← S.agrees _ _ _ (h _ ht)]
  exact S.ode p a x t

theorem Valid.identify (h : S.Valid p a x b) (h₀ : f a = x)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (v p t (f t)) t) :
    EqOn f (S.run p a x) (uIcc a b) :=
  S.unique ordConnected_uIcc left_mem_uIcc (h₀.trans (S.init _ _ _).symm)
    hf (fun t _ => S.ode p a x t) h

theorem valid_of_solution (S : Solver v) (h₀ : f a = x)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (v p t (f t)) t)
    (hu : ∀ t ∈ uIcc a b, (p,t,f t) ∈ S.U) : S.Valid p a x b := by
  obtain ⟨_,hl⟩ := S.lip
  intro t ht
  have hh : S.run p a x t = f t := by
    refine ivp_unique (hl p) ((S.init p a x).trans h₀.symm) (fun s _ => S.ode p a x s) ?_
    intro s hs
    have h := uIcc_subset_uIcc left_mem_uIcc ht hs
    rw [S.agrees _ _ _ (hu s h)]
    exact hf _ h
  rw [hh]
  exact hu _ ht

end Solver

theorem isOpen_segment {X : Type} [TopologicalSpace X] {g h : X → ℝ}
    (hg : Continuous g) (hh : Continuous h) {U : Set (X × ℝ)} (ho : IsOpen U) :
    IsOpen {x | ∀ t ∈ uIcc (g x) (h x), (x,t) ∈ U} := by
  let F := fun z : X × ℝ => (z.1,AffineMap.lineMap (g z.1) (h z.1) z.2)
  have hF : Continuous F := by
    simp only [F,AffineMap.lineMap_apply_module']
    fun_prop
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hi : {x} ×ˢ Icc (0:ℝ) 1 ⊆ F ⁻¹' U := by
    rintro ⟨x',r⟩ ⟨hx',hr⟩
    change x' = x at hx'
    subst x'
    apply hx
    rw [← segment_eq_uIcc,segment_eq_image_lineMap]
    exact ⟨r,hr,rfl⟩
  obtain ⟨A,B,hA,_,ha,hb,hh'⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (ho.preimage hF) hi
  filter_upwards [hA.mem_nhds (ha (mem_singleton x))] with y hy
  intro t ht
  rw [← segment_eq_uIcc,segment_eq_image_lineMap] at ht
  obtain ⟨r,hr,rfl⟩ := ht
  exact hh' (show (y,r) ∈ A ×ˢ B from ⟨hy,hb hr⟩)

namespace Solver
variable {v : Λ → ℝ → E → E} {S : Solver v} {p : Λ} {x : E} {f g : ℝ → E} {I : Set ℝ}

theorem valid_open (S : Solver v) :
    IsOpen {z : Λ × ℝ × E × ℝ | S.Valid z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  let F := fun z : (Λ × ℝ × E × ℝ) × ℝ =>
    (z.1.1,z.2,S.run z.1.1 z.1.2.1 z.1.2.2.1 z.2)
  have hc : Continuous F := continuous_fst.fst.prodMk
    (continuous_snd.prodMk (S.smooth.continuous.comp
      (f := fun z : (Λ × ℝ × E × ℝ) × ℝ => (z.1.1,z.1.2.1,z.1.2.2.1,z.2)) (by fun_prop)))
  exact isOpen_segment continuous_snd.fst continuous_snd.snd.snd (S.opened.preimage hc)

end Solver
end Flow
end ReturnLaws

