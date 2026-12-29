module

public import Statement
public import Proofs.Jets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform first order estimates for jets with a small parameter -/

open Asymptotics

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f f₁ : ℝ → ℝ → E} {g g₁ : ℝ → E} {p : ℝ → ℝ → F} {q : ℝ → F}
  {x a b : ℝ} {i j k : ℕ}

/-- Positive parameter approaching zero, and an independent slow variable near x. -/
def tube (x : ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 x)

theorem tube_pos (x : ℝ) : ∀ᶠ z in tube x, 0 < z.1 :=
  (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).prod_inl _

theorem tube_le (x : ℝ) : tube x ≤ 𝓝 (0,x) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

theorem tube_local {P : ℝ → ℝ → Prop} (h : ∀ᶠ z in tube x, P z.1 z.2) :
    ∀ᶠ z in tube x, ∀ᶠ t in 𝓝 z.2, P z.1 t := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  filter_upwards [(show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ u from hu).prod_inl (𝓝 x),
    (eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ v from hv)).prod_inr (𝓝[>] (0:ℝ))]
    with z hu' hv'
  exact hv'.mono fun y hy => h (a := (z.1,y)) ⟨hu',hy⟩

theorem tube_at {P : ℝ → ℝ → Prop} (h : ∀ᶠ z in tube x, P z.1 z.2) :
    Small fun e => P e x :=
  h.curry.mono fun _ h' => h'.self_of_nhds

theorem cd_deriv {m n : ℕ∞ω} (h : ContDiffAt ℝ n g x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (deriv g) x :=
  (h.fderiv_right hm).clm_apply (contDiffAt_const (c := (1:ℝ)))

/-- A joint, locally uniform O(ε) bound for the errors in derivatives through j. -/
structure JetClose (j : ℕ) (f : ℝ → ℝ → E) (g : ℝ → E) (x : ℝ) : Prop where
  model : ContDiffAt ℝ j g x
  regular : ∀ᶠ z in tube x, ContDiffAt ℝ j (f z.1) z.2
  error : ∀ i ≤ j, (fun z => iteratedDeriv i (f z.1) z.2 - iteratedDeriv i g z.2)
    =O[tube x] (fun z => z.1)


namespace JetClose

theorem value (h : JetClose j f g x) :
    (fun z => f z.1 z.2 - g z.2) =O[tube x] (fun z => z.1) := by
  simpa only [iteratedDeriv_zero] using h.error 0 (Nat.zero_le _)

theorem limit (h : JetClose j f g x) : Tendsto (fun z => f z.1 z.2) (tube x) (𝓝 (g x)) := by
  have he : Tendsto (fun z => z.1) (tube x) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    (h.value.trans_tendsto he).add (h.model.continuousAt.tendsto.comp tendsto_snd)

theorem mono (h : JetClose j f g x) (hle : i ≤ j) : JetClose i f g x :=
  ⟨h.model.of_le (by exact_mod_cast hle),
    h.regular.mono fun _ h' => h'.of_le (by exact_mod_cast hle),
    fun k hk => h.error k (hk.trans hle)⟩

theorem of_zero (hg : ContDiffAt ℝ 0 g x)
    (hf : ∀ᶠ z in tube x, ContDiffAt ℝ 0 (f z.1) z.2)
    (hv : (fun z => f z.1 z.2 - g z.2) =O[tube x] (fun z => z.1)) :
    JetClose 0 f g x := by
  refine ⟨by simpa using hg,by simpa using hf,?_⟩
  intro i hi
  simpa only [Nat.eq_zero_of_le_zero hi, iteratedDeriv_zero] using hv

theorem step (hg : ContDiffAt ℝ (j+1:ℕ) g x)
    (hf : ∀ᶠ z in tube x, ContDiffAt ℝ (j+1:ℕ) (f z.1) z.2)
    (hv : (fun z => f z.1 z.2 - g z.2) =O[tube x] (fun z => z.1))
    (hd : JetClose j (fun e => deriv (f e)) (deriv g) x) :
    JetClose (j+1) f g x := by
  refine ⟨hg,hf,?_⟩
  rintro (_|i) hi
  · simpa only [iteratedDeriv_zero] using hv
  · simpa only [iteratedDeriv_succ'] using hd.error i (Nat.le_of_succ_le_succ hi)

theorem diff (h : JetClose (j+1) f g x) :
    JetClose j (fun e => deriv (f e)) (deriv g) x := by
  refine ⟨cd_deriv h.model (by simp),h.regular.mono fun _ h' => cd_deriv h' (by simp),?_⟩
  intro i hi
  simpa only [iteratedDeriv_succ'] using h.error (i+1) (Nat.succ_le_succ hi)

theorem congr (h : JetClose j f g x)
    (hf : ∀ᶠ z in tube x, f z.1 z.2 = f₁ z.1 z.2)
    (hg : g =ᶠ[𝓝 x] g₁) : JetClose j f₁ g₁ x := by
  have h' := tube_local (P := fun e y => f e y = f₁ e y) hf
  refine ⟨h.model.congr_of_eventuallyEq hg.symm,?_,?_⟩
  · filter_upwards [h.regular,h'] with z hz hy
    exact hz.congr_of_eventuallyEq (EventuallyEq.symm hy)
  · intro i hi
    refine (h.error i hi).congr' ?_ .rfl
    filter_upwards [h',(hg.iteratedDeriv i).prod_inr (𝓝[>] (0:ℝ))] with z hz he
    rw [EventuallyEq.iteratedDeriv_eq i hz,he]


theorem pair (h : JetClose j f g x) (h' : JetClose j p q x) :
    JetClose j (fun e y => (f e y,p e y)) (fun y => (g y,q y)) x := by
  induction j generalizing f g p q with
  | zero =>
    exact ⟨h.model.prodMk h'.model, (h.regular.and h'.regular).mono fun _ hz =>
      hz.1.prodMk hz.2, fun i hi => by
        simp only [Nat.eq_zero_of_le_zero hi,iteratedDeriv_zero]
        exact h.value.prod_left h'.value⟩
  | succ j ih =>
    refine step (h.model.prodMk h'.model) ((h.regular.and h'.regular).mono fun _ hz =>
      hz.1.prodMk hz.2) (h.value.prod_left h'.value) ((ih h.diff h'.diff).congr ?_ ?_)
    · filter_upwards [h.regular,h'.regular] with z hz hz'
      exact ((hz.differentiableAt (by simp)).hasDerivAt.prodMk
        (hz'.differentiableAt (by simp)).hasDerivAt).deriv.symm
    · filter_upwards [h.model.eventually (by simp),h'.model.eventually (by simp)] with y hy hy'
      exact ((hy.differentiableAt (by simp)).hasDerivAt.prodMk
        (hy'.differentiableAt (by simp)).hasDerivAt).deriv.symm

theorem map_value (h : JetClose j f g x) {H : E → F} (hH : ContDiffAt ℝ 1 H (g x)) :
    (fun z => H (f z.1 z.2) - H (g z.2)) =O[tube x] (fun z => z.1) := by
  obtain ⟨K,s,hs,hk⟩ := hH.exists_lipschitzOnWith
  refine IsBigO.trans (IsBigO.of_bound (K:ℝ) ?_) h.value
  filter_upwards [h.limit.eventually (eventually_mem_set.mpr hs),
    ((h.model.continuousAt.tendsto).eventually (eventually_mem_set.mpr hs)).prod_inr
      (𝓝[>] (0:ℝ))] with z hz hy
  exact hk.norm_sub_le hz hy


theorem map_regular (h : JetClose j f g x) {H : E → F} (hH : ContDiffAt ℝ ∞ H (g x)) :
    ∀ᶠ z in tube x, ContDiffAt ℝ j (fun y => H (f z.1 y)) z.2 := by
  filter_upwards [h.regular,h.limit.eventually
    ((hH.of_le (m := j) (by simp)).eventually (by simp))] with z hz hy
  exact hy.comp z.2 hz

theorem map (h : JetClose j f g x) {H : E → F} (hH : ContDiffAt ℝ ∞ H (g x)) :
    JetClose j (fun e y => H (f e y)) (fun y => H (g y)) x := by
  induction j generalizing E with
  | zero =>
    apply of_zero ((hH.of_le (by simp)).comp x (by simpa using h.model))
    · simpa using h.map_regular hH
    · exact h.map_value (hH.of_le (by simp))
  | succ j ih =>
    refine step ((hH.of_le (by simp)).comp x h.model) (h.map_regular hH)
      (h.map_value (hH.of_le (by simp))) ?_
    let R := fun z : E × E => fderiv ℝ H z.1 z.2
    have hr : ContDiffAt ℝ ∞ R (g x,deriv g x) :=
      ((hH.fderiv_right (m := ∞) (by simp)).comp (g x,deriv g x) (f := Prod.fst) contDiffAt_fst).clm_apply contDiffAt_snd
    have ht := ih ((h.mono (Nat.le_succ _)).pair h.diff) hr
    have hd := (hH.of_le (m := 1) (by simp)).eventually (by simp)
    refine ht.congr ?_ ?_
    · filter_upwards [h.regular,h.limit.eventually hd] with z hz hy
      exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2
        (hz.differentiableAt (by simp)).hasDerivAt).deriv.symm
    · filter_upwards [h.model.eventually (by simp),h.model.continuousAt.eventually hd] with y hz hy
      exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y
        (hz.differentiableAt (by simp)).hasDerivAt).deriv.symm


theorem fixed (h : ContDiffAt ℝ j g x) : JetClose j (fun _ => g) g x := by
  refine ⟨h,(h.eventually (by simp)).prod_inr _,?_⟩
  intro i _
  exact IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp)

theorem parameter (j : ℕ) (x : ℝ) : JetClose j (fun e _ => e) (fun _ => 0) x := by
  refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro i _
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  by_cases hi : i = 0 <;> simp [iteratedDeriv_const,hi]

theorem smooth (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x)) (j : ℕ) :
    JetClose j f (f 0) x :=
  ((parameter j x).pair (fixed (g := id) contDiffAt_id)).map h

theorem freeze (h : JetClose j f g x) (y : ℝ) :
    JetClose j (fun e _ => f e x) (fun _ => g x) y := by
  refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro i _
  by_cases hi : i = 0
  · have ht : Tendsto (fun z : ℝ × ℝ => (z.1,x)) (tube y) (tube x) :=
      tendsto_fst.prodMk tendsto_const_nhds
    simpa only [hi,iteratedDeriv_zero,Function.comp_def] using h.value.comp_tendsto ht
  · exact IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp [iteratedDeriv_const,hi])

theorem smul {r : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hr : JetClose j r s x) (hf : JetClose j f g x) :
    JetClose j (fun e y => r e y • f e y) (fun y => s y • g y) x :=
  (hr.pair hf).map (H := fun z => z.1 • z.2) (by fun_prop)

theorem clm {B : ℝ → ℝ → E →L[ℝ] F} {A : ℝ → E →L[ℝ] F}
    (hb : JetClose j B A x) (hf : JetClose j f g x) :
    JetClose j (fun e y => B e y (f e y)) (fun y => A y (g y)) x :=
  (hb.pair hf).map (H := fun z => z.1 z.2) (by fun_prop)

theorem precomp {X : ℝ → ℝ} (h : JetClose j f g (X x)) (hX : ContDiffAt ℝ ∞ X x) :
    JetClose j (fun e y => f e (X y)) (fun y => g (X y)) x := by
  have ht : Tendsto (fun z : ℝ × ℝ => (z.1,X z.2)) (tube x) (tube (X x)) :=
    tendsto_fst.prodMk (hX.continuousAt.tendsto.comp tendsto_snd)
  have hm := h.model.comp x (hX.of_le (by simp))
  have hr : ∀ᶠ z in tube x, ContDiffAt ℝ j (fun y => f z.1 (X y)) z.2 := by
    filter_upwards [ht.eventually h.regular,((hX.of_le (m := j)
      (by simp)).eventually (by simp)).prod_inr (𝓝[>] (0:ℝ))] with z hz hy
    exact hz.comp z.2 hy
  have hv := h.value.comp_tendsto ht
  induction j generalizing f g with
  | zero => exact of_zero (by simpa [Function.comp_def] using hm) (by simpa using hr) hv
  | succ j ih =>
    have hd := fixed (cd_deriv (m := j) hX (by simp))
    have hd' := (hX.of_le (m := 1) (by simp)).eventually (by simp)
    refine step hm hr hv ((hd.smul (ih h.diff
      (h.diff.model.comp x (hX.of_le (by simp))) ?_ (h.diff.value.comp_tendsto ht))).congr ?_ ?_)
    · filter_upwards [ht.eventually h.diff.regular,((hX.of_le (m := j)
        (by simp)).eventually (by simp)).prod_inr (𝓝[>] (0:ℝ))] with z hz hy
      exact hz.comp z.2 hy
    · filter_upwards [ht.eventually h.regular,hd'.prod_inr (𝓝[>] (0:ℝ))] with z hz hy
      exact ((hz.differentiableAt (by simp)).hasDerivAt.scomp z.2
        (hy.differentiableAt one_ne_zero).hasDerivAt).deriv.symm
    · filter_upwards [hX.continuousAt.eventually (h.model.eventually (by simp)),hd'] with y hz hy
      exact ((hz.differentiableAt (by simp)).hasDerivAt.scomp y
        (hy.differentiableAt one_ne_zero).hasDerivAt).deriv.symm

end JetClose
end ReturnLaws
