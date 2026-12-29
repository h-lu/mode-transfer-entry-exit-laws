module

public import Statement
public import Proofs.GradeSize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniformity over every permitted choice of scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def scales (G : Graded n g q) (k : ℕ) (ζ L : ℝ) : Filter (Scale q) :=
  comap (fun S => (S.e,S.ξ)) (𝓝 (0,0)) ⊓ 𝓟 {S | G.ScaleOK k ζ L S}

theorem uniform_iff {P : Scale q → ℝ → ℝ → Prop} :
    G.Uniform k a b h ζ L P ↔
      ∀ᶠ S in G.scales k ζ L, ∀ u v, G.Ends a b h u v → P S u v := by
  rw [scales,eventually_inf_principal,eventually_comap,Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,?_⟩
    rintro _ hd S rfl hs
    simp only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff] at hd
    exact hh S hs ((le_abs_self _).trans_lt hd.1) hd.2
  rintro ⟨r,hr,hh⟩
  refine ⟨r,hr,fun S hs he hξ => hh ?_ S rfl hs⟩
  simpa only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs.eps,max_lt_iff] using
    And.intro he hξ

section
variable (G k ζ L)

theorem scale_ok : ∀ᶠ S in G.scales k ζ L, G.ScaleOK k ζ L S :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ hs => hs)

theorem scale_args : Tendsto (fun S => (S.e,S.ξ)) (G.scales k ζ L) (𝓝 (0,0)) :=
  tendsto_comap.mono_left inf_le_left

theorem scale_e : Tendsto Scale.e (G.scales k ζ L) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.comp (G.scale_args k ζ L),
    (G.scale_ok k ζ L).mono fun _ hs => hs.eps⟩

theorem scale_xi : Tendsto Scale.ξ (G.scales k ζ L) (𝓝 0) := continuousAt_snd.tendsto.comp (G.scale_args k ζ L)

theorem scale_e₀ : Tendsto Scale.e (G.scales k ζ L) (𝓝 0) := continuousAt_fst.tendsto.comp (G.scale_args k ζ L)

end

namespace Short
variable (hs : G.Short k a b)
include hs

theorem order : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hs.1.1

theorem coeff_null (ζ L : ℝ) (i j : Fin g) (hl : l < G.count i j) :
    ∀ tol > 0, ∀ᶠ S in G.scales k ζ L, ∀ e' ∈ ({0,S.e} : Set ℝ),
      |G.perturb (gradeOrder k) S.ξ e' i j l| ^ (1 / ((G.count i j - l : ℕ) : ℝ)) < tol := by
  intro tol htol
  let f := fun p : Vec q × ℝ => |G.perturb (gradeOrder k) p.1 p.2 i j l| ^
    (1 / ((G.count i j - l : ℕ) : ℝ))
  have hh := (hs.perturb_smooth (gradeOrder k) i j l).self_of_nhds.continuousAt
  have hp : 0 < 1 / ((G.count i j - l : ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr
    (Nat.sub_pos_of_lt hl))
  have hc : ContinuousAt f (0,0) := hh.abs.rpow_const (Or.inr hp.le)
  have hz : f (0,0) = 0 := by simp only [f,perturb_zero,abs_zero,Real.zero_rpow hp.ne']
  have hf : ∀ᶠ p in 𝓝 (0,0), f p < tol := hc.eventually (gt_mem_nhds (hz.trans_lt htol))
  have hv := G.scale_xi k ζ L
  filter_upwards [(hv.prodMk_nhds (G.scale_e₀ k ζ L)).eventually hf,
    (hv.prodMk_nhds tendsto_const_nhds).eventually hf] with S he hz'
  intro e' he'
  rcases (show e' = 0 ∨ e' = S.e from by simpa using he') with rfl|rfl
  · exact hz'
  exact he

theorem size_null (hr : ScaleRange k ζ L) :
    Tendsto (G.size k ζ) (G.scales k ζ L) (𝓝 0) := by
  have hp := hr.pos hs.order
  have he := (G.scale_e₀ k ζ L).rpow_const (.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at he
  have hx := (G.scale_xi k ζ L).norm
  rw [norm_zero] at hx
  apply tendsto_order.mpr
  refine ⟨fun _ hl => (G.scale_ok k ζ L).mono fun _ hs =>
    hl.trans (G.size_pos k ζ hs.eps),?_⟩
  intro r h₀
  have hδ := half_pos h₀
  have hv : ∀ᶠ S in G.scales k ζ L, ∀ i j, ∀ l < G.count i j, ∀ e' ∈ ({0,S.e} : Set ℝ),
      |G.perturb (gradeOrder k) S.ξ e' i j l| ^ (1 / ((G.count i j - l : ℕ) : ℝ)) < r/2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (eventually_all_finite (finite_Iio (G.count i j))).mpr
      (fun _ hl => hs.coeff_null ζ L i j hl _ hδ)
  filter_upwards [hv,hx.eventually (gt_mem_nhds hδ),he.eventually (gt_mem_nhds hδ)] with S hh hξ hε
  exact (size_le hε.le hξ.le (fun _ _ _ hl _ he' => (hh _ _ _ hl _ he').le)).trans_lt
    (half_lt_self h₀)


theorem alpha (hr : ScaleRange k ζ L) :
    Tendsto Scale.α (G.scales k ζ L) (𝓝[>] 0) := by
  have hh := (hs.size_null hr).const_mul L
  rw [mul_zero] at hh
  have he := G.scale_ok k ζ L
  exact tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero' (he.mono fun _ ht => ht.pos.le) (he.mono fun _ ht => ht.upper) hh,
      he.mono fun _ ht => ht.pos⟩

omit hs in
theorem eta (G : Graded n g q) (hr : ScaleRange k ζ L) :
    Tendsto Scale.η (G.scales k ζ L) (𝓝[>] 0) := by
  have hh := ((G.scale_e₀ k ζ L).rpow_const (Or.inr hr.gap.le)).const_mul (L^2)
  rw [Real.zero_rpow hr.gap.ne',mul_zero] at hh
  have he := G.scale_ok k ζ L
  exact tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero' (he.mono fun _ ht => ht.eta_pos.le) (he.mono fun _ ht => ht.eta_le) hh,
      he.mono fun _ ht => ht.eta_pos⟩

theorem coord (hr : ScaleRange k ζ L) (hh : 0 < h) (R : ℝ) :
    ∀ᶠ S in G.scales k ζ L, ∀ u v, G.Ends a b h u v →
      S.t G.c u < -R ∧ R < S.t G.c v := by
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).const_mul R
  rw [mul_zero] at ht
  filter_upwards [G.scale_ok k ζ L,ht.eventually (gt_mem_nhds hh)] with S he hv u v hu
  rw [Scale.t,Scale.t,div_lt_iff₀ he.pos,lt_div_iff₀ he.pos]
  constructor <;> linarith only [hv,hu.1.2,hu.2.1]

theorem reduce (ζ L : ℝ) (J : ℕ) :
    ∀ᶠ S in G.scales k ζ L, Valid g (G.A S.ξ) (G.R S.ξ) J a b S.e := by
  obtain ⟨r,hr,hh⟩ := hs.valid J
  filter_upwards [(G.scale_xi k ζ L).eventually (Metric.ball_mem_nhds _ hr),
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr)] with S hξ he
  have hv := hh S.ξ hξ
  have hi : Icc 0 S.e ⊆ Icc (0:ℝ) r := Icc_subset_Icc_right he.le
  exact ⟨fun j hj => ⟨(hv.1 _ hj).1.mono (prod_mono hi (Subset.refl _)),
    fun x hx => ⟨fun _ ht => ((hv.1 _ hj).2 x hx).1 _ (hi ht),((hv.1 _ hj).2 x hx).2⟩⟩,hv.2⟩

end Short
end Graded
end ReturnLaws
