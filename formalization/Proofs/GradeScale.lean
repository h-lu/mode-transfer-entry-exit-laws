module

public import Statement
public import Proofs.GradeRenormalize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Perturbations in the physical small parameter and the prescribed window scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

theorem Short.perturb_bound (hs : G.Short k a b) (J : ℕ) (i j : Fin g) (l : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ p : Vec q × ℝ in 𝓝 (0,0),
      |G.perturb J p.1 p.2 i j l - G.perturb J p.1 0 i j l| ≤ L * |p.2| := by
  obtain ⟨K,W,hw,hK⟩ := ((hs.perturb_smooth J i j l).self_of_nhds.of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have hc : ContinuousAt (fun p : Vec q × ℝ => (p.1,(0:ℝ))) (0,0) := by fun_prop
  filter_upwards [eventually_ge_atTop (K:ℝ)] with L hl
  filter_upwards [hw,hc.preimage_mem_nhds hw] with p hp hq
  have ht := hK.dist_le_mul _ hp _ hq
  simp only [Real.dist_eq,Prod.dist_eq,dist_self,sub_zero,max_eq_right,abs_nonneg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))


theorem Short.perturb_uniform (hs : G.Short k a b) (J : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ p : Vec q × ℝ in 𝓝 (0,0), ∀ i j, ∀ l < G.count i j,
      |G.perturb J p.1 p.2 i j l - G.perturb J p.1 0 i j l| ≤ C * |p.2| := by
  suffices H : ∀ᶠ C : ℝ in atTop, ∀ i j, ∀ l < G.count i j,
      ∀ᶠ p : Vec q × ℝ in 𝓝 (0,0),
        |G.perturb J p.1 p.2 i j l - G.perturb J p.1 0 i j l| ≤ C * |p.2| from
    H.mono fun _ h => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_all_finite (finite_Iio _)).mpr (h i j)
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (eventually_all_finite (finite_Iio _)).mpr fun l _ => hs.perturb_bound J i j l

theorem root_bound (hL : 1 ≤ L) (ha : 0 < α) (ha' : α ≤ 1) (hp : 0 < m) (hm : m ≤ k)
    (hd : |d| ≤ L*α^k) : |d|^(1/(m:ℝ)) ≤ L*α := by
  have hu : L ≤ L^m := by
    simpa using pow_le_pow_right₀ hL hp
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  rw [one_div]
  calc
    _ ≤ ((L*α)^m)^((m:ℝ)⁻¹) := by
      rw [mul_pow]
      exact Real.rpow_le_rpow (abs_nonneg _) (hd.trans (mul_le_mul hu
        (pow_le_pow_of_le_one ha.le ha' hm) (by positivity) (by positivity))) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hp.ne'

theorem chain_alpha (k : ℕ) (e : ℝ) :
    (chainScale k 1 e).α = e^(1/(k:ℝ)) := by simp [chainScale,exponent]

theorem chain_power (hk : 0 < k) (he : 0 < e) : (chainScale k 1 e).α ^ k = e := by
  rw [chain_alpha,one_div,Real.rpow_inv_natCast_pow he.le hk.ne']


section Windows
variable {G : Graded n g 0}

theorem Short.window_scale (hs : G.Short k a b) :
    ∃ L ≥ 1, Small fun e => G.ScaleOK k (1/(k:ℝ)) L (chainScale k 1 e) := by
  obtain ⟨L,hL,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hs.perturb_uniform (gradeOrder k))).exists
  have ht : Tendsto (fun e : ℝ => ((0:Vec 0),e)) (𝓝[>] 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually hb,
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))] with e h₀ hv h₁
  have he : 0 < e := h₀
  let S := chainScale k 1 e
  have ha : 0 < S.α := by rw [chain_alpha]; positivity
  have hp := G.size_pos (S := S) k (1/(k:ℝ)) he
  have hlu := le_mul_of_one_le_left ha.le hL
  refine ⟨he,ha,hp,size_le ?_ ?_ ?_,?_⟩
  · exact (chain_alpha k e).symm.le.trans hlu
  · change ‖(0:Vec 0)‖ ≤ L*S.α
    rw [norm_zero]
    exact ha.le.trans hlu
  · intro i j l hl e' he'
    have hu : S.α ≤ 1 := by
      rw [chain_alpha]
      exact Real.rpow_le_one he.le (le_of_lt h₁) (by positivity)
    apply root_bound hL ha hu (Nat.sub_pos_of_lt hl) ((Nat.sub_le _ _).trans (hs.count_le i j))
    rw [chain_power hs.order he]
    rcases (show e' = 0 ∨ e' = e by simpa [S,chainScale] using he') with rfl|rfl
    · rw [show S.ξ = 0 from rfl,perturb_zero,abs_zero]
      exact mul_nonneg (zero_le_one.trans hL) he.le
    simpa [chainScale,perturb_zero,abs_of_pos he] using hv i j l hl
  · refine le_trans ?_ (le_mul_of_one_le_left hp.le hL)
    rw [chain_alpha]
    exact le_max_of_le_left (le_max_left _ _)


theorem window_range (hk : 3 ≤ k) (hL : 1 ≤ L) : ScaleRange k (1/(k:ℝ)) L := by
  refine ⟨le_rfl,one_div_lt_one_div_of_lt (by norm_num) ?_,hL⟩
  exact_mod_cast (show 2 < k by omega)

theorem chain_scales (hL : Small fun e => G.ScaleOK k (1/(k:ℝ)) L (chainScale k 1 e)) :
    Tendsto (chainScale k 1) (𝓝[>] 0) (G.scales k (1/(k:ℝ)) L) := by
  rw [scales,tendsto_inf,tendsto_comap_iff]
  exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
    tendsto_principal.mpr hL⟩

theorem Short.window_change (hs : G.Short k a b) (hk : 3 ≤ k) (hh : 0 < h)
    (hR : 0 < R) (hC : 0 < C) (ht : 0 < tol) :
    Small fun e => ∀ u v, G.Ends a b h u v → G.Renormalize k R C u v tol (chainScale k 1 e) := by
  obtain ⟨L,hL,hb⟩ := hs.window_scale
  exact (chain_scales hb).eventually (uniform_iff.mp
    (hs.renormalize hh (window_range hk hL) hR hC ht))

end Windows
end Graded
end ReturnLaws
