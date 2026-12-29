module

public import Statement
public import Proofs.GradeLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two gapped tails of Lemma 6.3 -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem line_near (ht : t ≠ 0)
    (hd : ∀ᶠ p in 𝓝 (S.ξ,S.e,S.x G.c t), ContDiffAt ℝ ∞ (G.reduced (gradeOrder k)) p)
    (hu : Good (G.orient (sgn t)) (G.H k S S.e t) 0) :
    ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ (fun z => ((G.line k S z).r,(G.line k S z).l)) y := by
  have hh := H_smooth (S := S) (G := G) (k := k) (e := S.e) ht hd.self_of_nhds
  have hc : ContinuousAt (fun y => (S.ξ,S.e,S.x G.c y)) t := by unfold Scale.x; fun_prop
  obtain ⟨γ,hg,he⟩ := hu.local_choice.2
  filter_upwards [constant_side ht,hh.continuousAt.eventually he,hc.eventually hd] with y hy hY hd'
  rw [← hy.2.1] at hY
  exact line_smooth (S := S) (k := k) (G := G) hy.1 hd' (hY.mono hg.le)

theorem Short.reduced_uniform (hs : G.Short k a b) (ζ L : ℝ) (J : ℕ) :
    ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc a b, ∀ᶠ p in 𝓝 (S.ξ,S.e,x),
      ContDiffAt ℝ ∞ (G.reduced J) p := by
  obtain ⟨r,hr,hh⟩ := tube_args (P := fun p => ContDiffAt ℝ ∞ (G.reduced J) p)
    (fun x hx => hs.reduced_near hx J 0)
  filter_upwards [G.scale_ok k ζ L,(G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr),
    (G.scale_xi k ζ L).eventually (Metric.ball_mem_nhds _ hr)] with S hS he hξ
  exact hh _ hξ _ ⟨hS.eps.le,he.le⟩

theorem x_mem (ha : 0 < S.α) {c : ℝ} (ht : t ∈ Icc (S.t c u) (S.t c v)) :
    S.x c t ∈ Icc u v := by
  rw [mem_Icc,Scale.t,Scale.t,div_le_iff₀ ha,le_div_iff₀ ha] at ht
  rw [mem_Icc,Scale.x,mul_comm]
  constructor <;> linarith only [ht.1,ht.2]

theorem tail_mem (hR : 0 < R) (hu : u < -R) (hv : R < v)
    (ht : t ∈ Icc u (-R) ∪ Icc R v) : R ≤ |t| ∧ t ∈ Icc u v := by
  rcases ht with ht|ht
  · have hn : t < 0 := ht.2.trans_lt (neg_neg_of_pos hR)
    rw [abs_of_neg hn]
    exact ⟨by linarith only [ht.2],ht.1,(hn.trans (hR.trans hv)).le⟩
  have hp := hR.trans_le ht.1
  rw [abs_of_pos hp]
  exact ⟨ht.1,((hu.trans (neg_neg_of_pos hR)).trans hp).le,ht.2⟩


theorem Far.tails (hf : G.Far k a b δ γ M) (hs : G.Short k a b)
    (hr : ScaleRange k ζ L) (hγ : 0 < γ) (hδ : 0 < δ) (hh : 0 < h) (hu : Reach k L δ R) :
    G.Uniform k a b h ζ L (fun S u v => G.Tails k S u v R γ) := by
  rw [uniform_iff]
  filter_upwards [hs.inBox ζ L hδ,hs.reduced_uniform ζ L (gradeOrder k),hs.coord hr hh R]
    with S hb hd hc u v he
  obtain ⟨hl,hr'⟩ := hc u v he
  let T := Icc (S.t G.c u) (-R) ∪ Icc R (S.t G.c v)
  have ht (t) (h : t ∈ T) : R ≤ |t| ∧ S.x G.c t ∈ Icc a b := by
    obtain ⟨h₁,h₂⟩ := tail_mem hu.pos hl hr' h
    exact ⟨h₁,he.sub (x_mem hb.ok.pos h₂)⟩
  have hgood (t) (h : t ∈ T) : Good (G.orient (sgn t)) (G.H k S S.e t) 0 :=
    (hf.actual hs hr hu hb (ht _ h).1 (ht _ h).2 (e := S.e) (by simp)).mono hγ.le
  refine ⟨hl,hr',?_,?_⟩
  · apply SmoothNear.of_eventually
    intro t ht'
    obtain ⟨h₁,h₂⟩ := ht _ ht'
    exact line_near (hu.ne h₁) (hd _ h₂) (hgood _ ht')
  intro t ht'
  obtain ⟨h₁,h₂⟩ := ht _ ht'
  refine ⟨line_spec (hu.ne h₁) (hgood _ ht'),?_⟩
  intro e he'
  rw [← G.absc_H _ _ _ (hu.ne h₁)]
  exact (hf.actual hs hr hu hb h₁ h₂ he').1

theorem Short.tails (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hh : 0 < h) :
    ∀ᶠ R in atTop, ∃ γ > 0, G.Uniform k a b h ζ L (fun S u v => G.Tails k S u v R γ) := by
  obtain ⟨γ,hγ,M,_,δ,hδ,hf⟩ := hs.far
  filter_upwards [reach k L hδ] with R hu
  exact ⟨γ,hγ,hf.tails hs hr hγ hδ hh hu⟩

end Graded
end ReturnLaws
