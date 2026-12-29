module

public import Statement
public import Proofs.StableBox
public import Proofs.WindowStable
public import Proofs.WindowFlow
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform decay after a fixed shift of a continuous normalizing rate -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {μ : ℝ → ℝ → ℝ}

theorem compact_gap (hf : ContinuousOn (F 0) (Icc a b))
    (hμ : ContinuousOn (μ 0) (Icc a b))
    (hb : ∀ x ∈ Icc a b, Below (F 0 x - μ 0 x • (1:Op n)) 0) :
    ∃ δ > 0, ∀ x ∈ Icc a b, Below (F 0 x - (μ 0 x - δ) • (1:Op n)) 0 := by
  let I := Icc a b
  have hh : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ I,
      Below (F 0 x - (μ 0 x - d) • (1:Op n)) 0 := by
    have he : ∀ᶠ d : ℝ in 𝓝 0, ∀ x : I,
        Below (F 0 x - (μ 0 x - d) • (1:Op n)) 0 := by
      have hz := isCompact_univ (X := I)
      suffices hh : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ (Set.univ : Set I),
          Below (F 0 x - (μ 0 x - d) • (1:Op n)) 0 by simpa using hh
      apply hz.eventually_forall_of_forall_eventually
      intro x _
      have h₁ : Continuous (fun p : ℝ × I => F 0 p.2) :=
        (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_snd
      have h₂ : Continuous (fun p : ℝ × I => μ 0 p.2) :=
        (continuousOn_iff_continuous_domRestrict.mp hμ).comp continuous_snd
      have hc := (h₁.sub ((h₂.sub continuous_fst).smul (continuous_const (y := (1:Op n)))))
      have hd := hc.continuousAt (x := (0,x))
      have he : Below (F 0 x - (μ 0 x - 0) • (1:Op n)) 0 := by
        rw [sub_zero]; exact hb x x.property
      exact hd.eventually he.near
    exact he.mono fun _ h x hx => h ⟨x,hx⟩
  exact (ScaleLimit.pos.and (hh.filter_mono nhdsWithin_le_nhds)).exists

theorem decay_strip
    (hf : ∀ x ∈ Icc a b, ContinuousAt (Function.uncurry F) (0,x))
    (hμ : ∀ x ∈ Icc a b, ContinuousAt (Function.uncurry μ) (0,x))
    (hb : ∀ x ∈ Icc a b, Below (F 0 x - μ 0 x • (1:Op n)) 0)
    (hc : ∀ e, ContinuousOn (F e) (Icc a b) ∧ ContinuousOn (μ e) (Icc a b)) :
    ∃ C > 0, ∃ δ > 0, Small fun e => OnPairs a b fun s t =>
      ‖normEvol (F e) (μ e) e t s‖ ≤ C * Real.exp (-(δ*(t-s))/e) := by
  obtain ⟨δ,hδ,hd⟩ := compact_gap (hc 0).1 (hc 0).2 hb
  let B := fun q : Param => F q.2
  let ν := fun q : Param => fun x => μ q.2 x - δ
  have hw (q) : ContinuousOn (ν q) (Icc a b) := (hc q.2).2.sub continuousOn_const
  obtain ⟨C,hC,hk⟩ := stable_strip (a := a) (b := b) (B := B) (μ := ν) (by
    intro x hx
    have ht : ContinuousAt (fun u : Site => (u.1.2,u.2)) (0,x) := by fun_prop
    exact ((hf x hx).comp (x := (0,x)) (f := fun u : Site => (u.1.2,u.2)) ht).sub ((((hμ x hx).comp (x := (0,x)) (f := fun u : Site => (u.1.2,u.2)) ht).sub continuousAt_const).smul
      continuousAt_const)) hd (Eventually.of_forall fun q => ⟨(hc q.2).1,hw q⟩)
  have ht : Tendsto (fun e : ℝ => ((0:ℝ),e)) (𝓝[>] 0) approach :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ScaleLimit.id_zero,ScaleLimit.pos⟩
  refine ⟨C,hC,δ,hδ,?_⟩
  filter_upwards [ht.eventually hk] with e he s hs t ht'
  have hm : (∫ x in s..t, ν (0,e) x - μ e x) = -(δ*(t-s)) := by
    simp only [ν,sub_right_comm (μ e _) δ,sub_self,zero_sub,intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [change_rate _ _ (hc e).2 (hw (0,e)) hs ⟨hs.1.trans ht'.1,ht'.2⟩,hm,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (he _ hs _ ht') (Real.exp_pos _).le

end Window
end ReturnLaws
