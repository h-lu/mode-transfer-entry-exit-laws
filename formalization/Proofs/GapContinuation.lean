module

public import Statement
public import Proofs.GapArc

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform local choices of the two oriented eigenvectors at cut endpoints -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Plant Metric Spectral Lyapunov
variable {n : ℕ} {S : Set (Triple n)} {A : Op n} {L C r δ η : ℝ} {z : Triple n}

def Simple (z : Triple n) :=
  Leader z.1 (absc z.1) 0 ∧ UnitLine z.1 (absc z.1) z.2.1 z.2.2

theorem Simple.stable (h : Simple z) : Below (clear z) 0 := by
  rw [clear,h.2.1.1,map_smul,h.2.1.2.2,smul_eq_mul,mul_one]
  exact h.1.damped h.2.1

def lift (φ : Test n) (A : Op n) : Triple n := (A,Spectral.choose φ A)

theorem Simple.selection (h : Simple z) :
    ∃ φ : Test n, lift φ z.1 = z ∧ 0 < φ z.2 ∧ Good φ z.1 0 := by
  let φ := z.2.2.comp (ContinuousLinearMap.fst ℝ (Vec n) (Row n))
  have hp : 0 < φ z.2 := by
    change 0 < z.2.2 z.2.1
    rw [h.2.1.2.2]
    exact one_pos
  have hu : Selected φ z.1 z.2 := ⟨h.2,hp⟩
  have hg : Good φ z.1 0 := ⟨h.1,z.2,hu⟩
  exact ⟨φ,Prod.ext rfl (hu.unique h.1 hg.selected),hp,hg⟩

def LocalChoice (S : Set (Triple n)) (η C r : ℝ) (z : Triple n) :=
  ∃ φ : Test n, lift φ z.1 = z ∧ ∀ A ∈ ball z.1 r,
    Simple (lift φ A) ∧ lift φ A ∈ cthickening η S ∧
      FirstBounds (lift φ) A C

theorem branch_open (hz : z ∈ S) (h : Simple z) (hη : 0 < η) :
    ∃ φ : Test n, ∃ C > 0, ∃ r > 0, 0 < φ z.2 ∧
      ∀ A ∈ ball z.1 r, Good φ A 0 ∧
        lift φ A ∈ cthickening η S ∧ FirstBounds (lift φ) A C := by
  obtain ⟨φ,hφ,hp,hg⟩ := h.selection
  obtain ⟨hd,g,hg',hw⟩ := hg.local_choice
  have hc : ContDiffAt ℝ ∞ (lift φ) z.1 := contDiffAt_id.prodMk hd
  have hs := (hc.of_le (m := 1) (by simp)).eventually (by simp)
  have hr := hc.continuousAt.eventually (ball_mem_nhds (lift φ z.1) hη)
  obtain ⟨C,hC,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop ‖lift φ z.1‖).and (eventually_gt_atTop ‖fderiv ℝ (lift φ) z.1‖))).exists
  obtain ⟨r,hr₀,ht⟩ := Metric.eventually_nhds_iff.mp
    (hw.and (hs.and (hr.and ((hc.continuousAt.norm.eventually (gt_mem_nhds hv.1)).and
      ((hc.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds hv.2))))))
  refine ⟨φ,C,hC,r,hr₀,hp,fun A ha => ?_⟩
  obtain ⟨hu,hc',hm,h₁,h₂⟩ := ht ha
  exact ⟨hu.mono hg'.le,
    mem_cthickening_of_dist_le _ _ _ _ (hφ.symm ▸ hz) (mem_ball.mp hm).le,
    hc',h₁.le,h₂.le⟩

theorem branch_uniform (hS : IsCompact S) (h : ∀ z ∈ S, Simple z) (hη : 0 < η) :
    ∃ C > 0, ∃ r > 0, ∀ z ∈ S, LocalChoice S η C r z := by
  let l := (atTop : Filter ℝ) ×ˢ 𝓝[>] (0:ℝ)
  have ht : ∀ᶠ p in l, ∀ z ∈ S, z ∈ S → LocalChoice S η p.1 p.2 z := by
    apply compact_filter hS
    intro z hz
    obtain ⟨φ,C,hC,r,hr,hp,hh⟩ := branch_open hz (h _ hz) hη
    have he : ∀ᶠ y in 𝓝 z, 0 < φ y.2 :=
      (φ.continuous.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hp)
    have hf := (eventually_ge_atTop C).prod_mk
      (show ∀ᶠ u in 𝓝[>] 0, u < r/2 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr)))
    have hb : ∀ᶠ y in 𝓝 z, y.1 ∈ ball z.1 (r/2) :=
      continuousAt_fst.eventually (ball_mem_nhds _ (half_pos hr))
    filter_upwards [hf.prod_mk (he.and hb)] with p hp hz'
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := hp
    have hu := h p.2 hz'
    have hs : Selected φ p.2.1 p.2.2 := ⟨hu.2,h₂⟩
    have hg : Good φ p.2.1 0 := ⟨hu.1,p.2.2,hs⟩
    refine ⟨φ,Prod.ext rfl (hs.unique hu.1 hg.selected),fun A ha => ?_⟩
    have hm : A ∈ ball z.1 r := mem_ball.mpr ((dist_triangle A p.2.1 z.1).trans_lt
      ((add_lt_add ((mem_ball.mp ha).trans h₁) (mem_ball.mp h₃)).trans_eq (add_halves r)))
    obtain ⟨hg',hk,hd,hn,hD⟩ := hh A hm
    exact ⟨⟨hg'.1,hg'.selected.1⟩,hk,hd,hn.trans h₀,hD.trans h₀⟩
  obtain ⟨⟨C,r⟩,⟨hC,hr⟩,h'⟩ := (((eventually_gt_atTop (0:ℝ)).prod_mk ScaleLimit.pos).and ht).exists
  exact ⟨C,hC,r,hr,fun _ hz => h' _ hz hz⟩
end Passage
end ReturnLaws
