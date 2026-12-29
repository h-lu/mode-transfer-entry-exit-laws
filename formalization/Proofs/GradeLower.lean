module

public import Statement
public import Proofs.GradeDefect

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The complementary equation at the multiple crossing -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def coreStable (G : Graded n g q) := lowerBlock g (G.baseMat 0 G.c) - G.lc • (1 : Op (n-g))

theorem Short.root_c (hs : G.Short k a b) :
    (cp (groupBlock g (G.baseMat 0 G.c))).eval (G.lc:ℂ) = 0 := by
  have hh := hs.shape (Ioo_subset_Icc_self hs.center)
  have hz : cp (G.U G.c) = cp (0 : Op g) := by
    refine cp_triangular G.level (fun i j hij => ?_) (fun i j _ => ?_)
    · rw [(hh.2 _ _).2.2 hij]; simp
    simp
  have ht : (cp (groupBlock g (G.baseMat 0 G.c)-G.lc • 1)).eval 0 = 0 := by
    rw [hh.1,sub_self,op_zero_smul,add_zero,add_sub_cancel_left,hz]
    simp [cp,Matrix.charpoly_zero,G.dim_pos.ne']
  rw [spectral_shift,zero_add] at ht
  exact ht

theorem Short.core_stable (hs : G.Short k a b) : Below G.coreStable 0 := by
  have hb := (hs.2 _ (Ioo_subset_Icc_self hs.center)).2 _ hs.root_c
  intro z hz
  have ht := hb _ ((spectral_shift _ _ z).mp hz)
  rw [Complex.add_re,Complex.ofReal_re] at ht
  linarith only [ht]

theorem Short.control (hs : G.Short k a b) :
    ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ ∀ s t, Lyapunov.Control (fun _ => G.coreStable) s t K := by
  obtain ⟨K,hK⟩ := Lyapunov.control (B := fun _ => G.coreStable) (a := 0) (b := 0)
    (fun _ _ => hs.core_stable) (fun _ _ => contDiffAt_const)
  filter_upwards [eventually_ge_atTop K] with M hm
  have hc := hK.mono hm
  have hz : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  refine ⟨hc.large,fun s t => ⟨hc.large,fun _ _ => hs.core_stable,
    fun _ _ => differentiableAt_const _,fun _ _ => hc.bound 0 hz,?_,fun _ _ => hc.lower 0 hz⟩⟩
  intro t _
  change ‖deriv (fun _ : ℝ => Lyapunov.form G.coreStable) t‖ ≤ M
  rw [deriv_const',norm_zero]
  exact hc.pos.le

def lowerAt (G : Graded n g q) (k : ℕ) (S : Scale q) (r x : ℝ) :=
  G.lower (gradeOrder k) (S.ξ,S.e,x) - r • (1 : Op (n-g))

def coreAt (G : Graded n g q) (k : ℕ) (S : Scale q) (t z : ℝ) :=
  G.lowerAt k S (G.lc + S.α*z) (S.x G.c t)


theorem Short.lower_bounds (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (J : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, Bounds (G.lower J) a b R M S :=
  hs.bounds hr hR fun _ hx => ((hs.near hx J).self_of_nhds.2 J le_rfl).lower_smooth _

theorem op_add_smul (r s : ℝ) (X : Op n) : (r+s) • X = r • X + s • X := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,add_apply,smul_apply,smul_apply,add_smul]

theorem Short.core_change (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (K : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ t ∈ Icc (-R) R,
      ∀ z : ℝ, |z| ≤ K → ‖G.coreAt k S t z - G.coreStable‖ ≤ H*S.α := by
  obtain ⟨M,hm,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hs.lower_bounds hr hR (gradeOrder k))).exists
  let C := max L R
  have hl : L ≤ C := le_max_left _ _
  have hr' : R ≤ C := le_max_right _ _
  filter_upwards [eventually_ge_atTop (M*C+K*‖(1:Op (n-g))‖)] with H hH
  filter_upwards [G.scale_ok k ζ L,hs.tiny hr,hb,hs.center_small hr R zero_lt_one]
    with S hS hs' hB hh t ht z hz
  have ha := hS.pos
  have hx := (hh.2.2 t ht).1
  have hd : |G.c-S.x G.c t| ≤ R*S.α := by
    rw [Scale.x,← sub_sub,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos ha,mul_comm R]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) ha.le
  have hv : max ‖S.ξ‖ (max S.e |G.c-S.x G.c t|) ≤ C*S.α :=
    max_le (hS.param_le.trans (mul_le_mul_of_nonneg_right hl ha.le)) (max_le
      ((hS.eps_small hr hs'.e_one).trans (mul_le_mul_of_nonneg_right hl ha.le))
      (hd.trans (mul_le_mul_of_nonneg_right hr' ha.le)))
  have hw := (hB.move _ hx G.c hd).trans (mul_le_mul_of_nonneg_left hv hm.le)
  rw [show G.lower (gradeOrder k) (0,0,G.c) = lowerBlock g (G.baseMat 0 G.c) from
    by rw [lower,fullPoly_zero]] at hw
  rw [coreAt,lowerAt,coreStable,op_add_smul,sub_sub_sub_comm,add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
  calc
    _ ≤ M*(C*S.α) + S.α*K*‖(1:Op (n-g))‖ :=
      add_le_add hw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz ha.le)
        (norm_nonneg _))
    _ = (M*C+K*‖(1:Op (n-g))‖)*S.α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH ha.le


theorem Short.core_close (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (K : ℝ) (hd : 0 < δ) :
    ∀ᶠ S in G.scales k ζ L, ∀ t ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ K →
      ‖G.coreAt k S t z - G.coreStable‖ ≤ δ := by
  obtain ⟨H,hH⟩ := (hs.core_change hr hR K).exists
  have hu := (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).const_mul H
  rw [mul_zero] at hu
  filter_upwards [hH,hu.eventually (gt_mem_nhds hd)] with S hS hh t ht z hz
  exact (hS t ht z hz).trans hh.le

theorem Short.core_ready (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ ∀ᶠ S in G.scales k ζ L, ∀ s t,
      Lyapunov.Ready (fun _ => G.coreStable) s t (S.η*S.α) K := by
  filter_upwards [hs.control] with K hK
  refine ⟨hK.1,?_⟩
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).mul
    (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr))
  rw [zero_mul] at ht
  have he := tendsto_nhdsWithin_iff.mpr (And.intro ht ((G.scale_ok k ζ L).mono
    (fun _ h => show _ ∈ Ioi (0:ℝ) from mul_pos h.eta_pos h.pos)))
  filter_upwards [he.eventually (hK.2 0 0).ready] with S hS s t
  exact ⟨hK.2 s t,hS.2⟩

end Graded
end ReturnLaws

