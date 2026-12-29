module

public import Statement
public import Proofs.PassagePlant

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniqueness against unrestricted competitors while the test trajectory is interior -/

namespace Flow

theorem interior_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {f g : ℝ → E} {C : ℝ≥0} {a : ℝ} {I : Set ℝ} {U : Set E}
    (ho : IsOpen U) (hv : ∀ t ∈ I, LipschitzOnWith C (v t) U)
    (hI : I.OrdConnected) (ha : a ∈ I) (h₀ : f a = g a)
    (hf : ∀ t ∈ I, HasDerivAt f (v t (f t)) t) (hg : ∀ t ∈ I, HasDerivAt g (v t (g t)) t)
    (hu : MapsTo g I U) : EqOn f g I := by
  have h (x) (hx : x ∈ I) : ∀ᶠ y in 𝓝[I] x, (f x = g x ↔ f y = g y) := by
    by_cases he : f x = g x
    · have ht := (hf x hx).continuousAt.eventually
        (ho.eventually_mem (show f x ∈ U from he.symm ▸ hu hx))
      obtain ⟨l,r,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds hx'.1 hx'.2)] with y hy hy'
      have h₁ := hI.uIcc_subset hx hy
      have h₂ := ordConnected_Ioo.uIcc_subset hx' hy'
      have hn : EqOn f g (uIcc x y) := by
        rcases le_total x y with hxy|hyx
        · rw [uIcc_of_le hxy] at h₁ h₂ ⊢
          exact ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => U)
            (fun t ht => hv t (h₁ (Ico_subset_Icc_self ht)))
            (fun t ht => (hf t (h₁ ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hf t (h₁ (Ico_subset_Icc_self ht))).hasDerivWithinAt)
            (fun t ht => hsub (h₂ (Ico_subset_Icc_self ht)))
            (fun t ht => (hg t (h₁ ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hg t (h₁ (Ico_subset_Icc_self ht))).hasDerivWithinAt)
            (fun t ht => hu (h₁ (Ico_subset_Icc_self ht))) he
        rw [uIcc_of_ge hyx] at h₁ h₂ ⊢
        exact ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ => U)
          (fun t ht => hv t (h₁ (Ioc_subset_Icc_self ht)))
          (fun t ht => (hf t (h₁ ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hf t (h₁ (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
          (fun t ht => hsub (h₂ (Ioc_subset_Icc_self ht)))
          (fun t ht => (hg t (h₁ ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hg t (h₁ (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
          (fun t ht => hu (h₁ (Ioc_subset_Icc_self ht))) he
      exact iff_of_true he (hn right_mem_uIcc)
    have hh := ((hf x hx).continuousAt.sub (hg x hx).continuousAt).eventually_ne (sub_ne_zero.mpr he)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy
    exact iff_of_false he (sub_ne_zero.mp hy)
  intro b hb
  exact (hI.isPreconnected.induction₂ (fun x y => f x = g x ↔ f y = g y) h
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ha hb).mp h₀

end Flow

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

abbrev Phase (n d : ℕ) := Vec d × Vec n
def nearby (P : Passage n d m) (ρ : ℝ) := ball P.w₀ ρ ×ˢ ball (0 : Vec n) ρ
def dynamics (P : Passage n d m) (a b e x : ℝ) (z : Phase n d) :=
  (a • P.G x z.1 z.2 e,b • P.F x z.1 z.2 e)
def multiplier (n d : ℕ) (a b : ℝ) : Output n d →L[ℝ] Phase n d :=
  let L := ContinuousLinearMap.snd ℝ ℝ (Phase n d)
  (a • ((ContinuousLinearMap.fst ℝ (Vec d) (Vec n)).comp L)).prod
    (b • ((ContinuousLinearMap.snd ℝ (Vec d) (Vec n)).comp L))

namespace Plant
variable (R : Plant K D γ ρ)
include R

theorem lipschitz (a b : ℝ) : ∃ M, ∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v,
    ∀ e ∈ Icc 0 ρ, LipschitzOnWith M ((D i).dynamics a b e x) ((D i).nearby ρ) := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport R.compact R.smooth (by simp)
  let L := multiplier n d a b
  refine ⟨‖L‖₊ * C * 1,?_⟩
  intro i hi x hx e he
  let g := fun z : Phase n d => address D i x z.1 z.2 e
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.mk_one
    intro u v
    simp [g,address,Prod.dist_eq,dist_nonneg]
  have ha : EqOn ((D i).dynamics a b e x) ((L ∘ R.φ) ∘ g) ((D i).nearby ρ) := by
    intro z hz
    dsimp only [Function.comp_apply,g]
    rw [R.agrees _ hi _ hx _ (ball_subset_closedBall hz.1) _ (ball_subset_closedBall hz.2)
      _ ⟨(neg_nonpos.mpr R.radius.le).trans he.1,he.2⟩]
    rfl
  intro u hu v hv
  rw [ha hu,ha hv]
  exact ((L.lipschitzWith.comp hC).comp hg) u v

theorem unique (hi : i ∈ K) (he : e ∈ Icc 0 ρ) {X : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → Phase n d}
    (hX : MapsTo X I (Icc (D i).a (D i).v)) (hI : OrdConnected I)
    (ht : t ∈ I) (h₀ : f t = g t)
    (hf : ∀ u ∈ I, HasDerivAt f ((D i).dynamics a b e (X u) (f u)) u)
    (hg : ∀ u ∈ I, HasDerivAt g ((D i).dynamics a b e (X u) (g u)) u)
    (hu : MapsTo g I ((D i).nearby ρ)) :
    EqOn f g I := by
  obtain ⟨M,hM⟩ := R.lipschitz a b
  exact Flow.interior_unique (v := fun x => (D i).dynamics a b e (X x))
    (isOpen_ball.prod isOpen_ball) (fun _ hx => hM i hi _ (hX hx) e he) hI ht h₀ hf hg hu

theorem straight_unique (hi : i ∈ K) (he : e ∈ Icc 0 ρ)
    {W W' : ℝ → Vec d} {Y Y' : ℝ → Vec n} (hb : b ∈ Icc (D i).a (D i).v)
    (hw : W (D i).a = W' (D i).a) (hy : Y (D i).a = Y' (D i).a)
    (hf : (D i).Straight e (D i).a b W Y) (hg : (D i).Straight e (D i).a b W' Y')
    (hu : ∀ x ∈ Icc (D i).a b, (W' x,Y' x) ∈ (D i).nearby ρ) :
    EqOn W W' (Icc (D i).a b) ∧ EqOn Y Y' (Icc (D i).a b) := by
  have ha := R.unique (a := 1) (b := 1/e) (X := id)
    (f := fun x => (W x,Y x)) (g := fun x => (W' x,Y' x))
    hi he (fun _ hx => Icc_subset_Icc_right hb.2 hx) ordConnected_Icc
    (left_mem_Icc.mpr hb.1) (Prod.ext hw hy) (fun x hx => by
      simpa only [dynamics,id_eq,one_smul] using (hf x hx).1.prodMk (hf x hx).2)
    (fun x hx => by
      simpa only [dynamics,id_eq,one_smul] using (hg x hx).1.prodMk (hg x hx).2) (fun _ hx => hu _ hx)
  exact ⟨fun _ hx => congrArg Prod.fst (ha hx),fun _ hx => congrArg Prod.snd (ha hx)⟩

end Plant
end Passage
end ReturnLaws
