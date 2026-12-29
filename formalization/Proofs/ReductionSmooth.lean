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


/-! ## Joint smoothness of the full moving basis, generator and corrections -/

set_option synthInstance.maxHeartbeats 180000
@[simp] theorem op_zero_smul {n : ℕ} (A : Op n) : (0 : ℝ) • A = 0 := by
  ext v
  simp

namespace Graded
open Reduction
variable {n g q k : ℕ} (G : Graded n g q) {a b : ℝ}

abbrev Args (q : ℕ) := Vec q × ℝ × ℝ

def generator (p : Args q) : Op n := G.A p.1 p.2.1 p.2.2

def frameAt (j : ℕ) (p : Args q) : Op n :=
  basis g (G.A p.1) (G.R p.1) j p.2.1 p.2.2

def transformed (j : ℕ) (p : Args q) : Op n :=
  full g (G.A p.1) (G.R p.1) j p.2.1 p.2.2

def correction (j : ℕ) (u : Vec q × ℝ) : Op n :=
  let W := fun t => G.transformed j (u.1,t,u.2)
  syl g (W 0) (coeff (j+1) W)

theorem frameAt_succ (j : ℕ) (p : Args q) :
    G.frameAt (j+1) p = G.frameAt j p *
      (1+p.2.1^(j+1) • G.correction j (p.1,p.2.2)) := by
  unfold frameAt
  rw [basis]
  rfl

@[simp] theorem frameAt_zero (j : ℕ) (ξ : Vec q) (x : ℝ) :
    G.frameAt j (ξ,0,x) = G.R ξ x := by
  induction j with
  | zero => exact basis.eq_1 ..
  | succ j ih => rw [frameAt_succ,ih]; simp

@[simp] theorem transformed_zero (j : ℕ) (ξ : Vec q) (x : ℝ) :
    G.transformed j (ξ,0,x) = G.baseMat ξ x := by
  change (G.frameAt j (ξ,0,x)).inverse * (G.A ξ 0 x * G.frameAt j (ξ,0,x) -
    (0 : ℝ) • deriv _ x) = _
  rw [frameAt_zero]
  simp [baseMat,mul_assoc]

structure Regular (j : ℕ) (p : Args q) : Prop where
  basis_smooth : ContDiffAt ℝ ∞ (G.frameAt j) p
  invertible : (G.frameAt j p).IsInvertible
  full_smooth : ContDiffAt ℝ ∞ (G.transformed j) p

variable {G} {p : Args q} {j : ℕ} {ξ : Vec q} {x : ℝ}

theorem regular_of_basis (hA : ContDiffAt ℝ ∞ G.generator p)
    (hB : ContDiffAt ℝ ∞ (G.frameAt j) p)
    (hi : (G.frameAt j p).IsInvertible) : G.Regular j p := by
  refine ⟨hB,hi,?_⟩
  have hI := (hi.contDiffAt_map_inverse (n := ∞)).comp p hB
  have hD : ContDiffAt ℝ ∞ (fun r : Args q =>
      deriv (fun y => G.frameAt j (r.1,r.2.1,y)) r.2.2) p := by
    apply partial_smooth (g := fun r : Args q => r.2.2) _ (by fun_prop)
    exact hB.comp (p,p.2.2) (f := fun r : Args q × ℝ => (r.1.1,r.1.2.1,r.2)) (by fun_prop)
  exact hI.mul ((hA.mul hB).sub (contDiffAt_snd.fst.smul hD))


theorem Regular.correction_smooth (h : G.Regular j (ξ,0,x))
    (hg : g ≤ n) (hs : Separated g (G.baseMat ξ x)) :
    ContDiffAt ℝ ∞ (G.correction j) (ξ,x) := by
  let W := fun u : Vec q × ℝ => fun t => G.transformed j (u.1,t,u.2)
  have hW : ContDiffAt ℝ ∞ (Function.uncurry W) ((ξ,x),0) :=
    h.full_smooth.comp ((ξ,x),0) (f := fun p : (Vec q × ℝ) × ℝ =>
      (p.1.1,p.2,p.1.2)) (by fun_prop)
  have h₀ : ContDiffAt ℝ ∞ (fun u => W u 0) (ξ,x) :=
    hW.comp (ξ,x) (f := fun u => (u,(0:ℝ))) (by fun_prop)
  have h₁ := coeff_smooth hW (j+1)
  have hi : (system g (W (ξ,x) 0)).IsInvertible :=
    system_invertible hg (by simpa [W] using hs)
  exact syl_smooth (H := fun u => W u 0) (U := fun u => coeff (j+1) (W u)) hi h₀ h₁

theorem Regular.next_smooth (h : G.Regular j p)
    (h₀ : G.Regular j (p.1,0,p.2.2))
    (hg : g ≤ n) (hs : Separated g (G.baseMat p.1 p.2.2)) :
    ContDiffAt ℝ ∞ (G.frameAt (j+1)) p := by
  have hx := (h₀.correction_smooth hg hs).comp p
    (f := fun r : Args q => (r.1,r.2.2)) (by fun_prop)
  have hpw : ContDiffAt ℝ ∞ (fun r : Args q => r.2.1^(j+1)) p := by fun_prop
  rw [show G.frameAt (j+1) = _ from funext (G.frameAt_succ j)]
  exact h.basis_smooth.mul (contDiffAt_const.add (hpw.smul hx))

theorem regular_eventually (hg : g ≤ n) (hs : Separated g (G.baseMat ξ x))
    (hi : (G.R ξ x).IsInvertible)
    (hR : ∀ᶠ u in 𝓝 (ξ,x), ContDiffAt ℝ ∞ (fun v : Vec q × ℝ => G.R v.1 v.2) u)
    (hA : ∀ᶠ p in 𝓝 (ξ,(0:ℝ),x), ContDiffAt ℝ ∞ G.generator p) (j : ℕ) :
    ∀ᶠ p in 𝓝 (ξ,(0:ℝ),x), G.Regular j p := by
  let π := fun p : Args q => (p.1,p.2.2)
  have hπ : ContDiff ℝ ∞ π := by unfold π; fun_prop
  induction j with
  | zero =>
    have hi' := hR.self_of_nhds.continuousAt.eventually hi.eventually_nhds
    filter_upwards [hA,(hπ.continuous.continuousAt (x := (ξ,0,x))).eventually
      (show ∀ᶠ u in 𝓝 (ξ,x), _ from hR.and hi')] with p ha hu
    apply regular_of_basis ha
    · exact hu.1.comp p hπ.contDiffAt
    · exact hu.2
  | succ j ih =>
    have hπ₀ : ContinuousAt (fun p : Args q => (p.1,(0:ℝ),p.2.2)) (ξ,0,x) := by fun_prop
    have hbase : ContinuousAt (fun p : Args q => G.baseMat p.1 p.2.2) (ξ,0,x) := by
      simp_rw [← G.transformed_zero j]
      exact ih.self_of_nhds.full_smooth.continuousAt.comp (f := fun p : Args q => (p.1,(0:ℝ),p.2.2)) hπ₀
    have hB : ∀ᶠ p in 𝓝 (ξ,(0:ℝ),x), ContDiffAt ℝ ∞ (G.frameAt (j+1)) p := by
      filter_upwards [ih,hπ₀.eventually ih,Separated.eventually (A := fun p : Args q => G.baseMat p.1 p.2.2) (p := (ξ,0,x)) hs hbase] with p hp hq hsep
      exact hp.next_smooth hq hg hsep
    have hi₀ : (G.frameAt (j+1) (ξ,0,x)).IsInvertible := by rwa [frameAt_zero]
    filter_upwards [hA,hB,hB.self_of_nhds.continuousAt.eventually hi₀.eventually_nhds]
      with p ha hb hi
    exact regular_of_basis ha hb hi


/-- A single radius for the parameter ball and the closed half interval in ε. -/
theorem tube_args {P : Args q → Prop}
    (h : ∀ x ∈ Icc a b, ∀ᶠ p in 𝓝 (0,0,x), P p) :
    ∃ r > 0, ∀ ξ ∈ Metric.ball (0 : Vec q) r, ∀ t ∈ Icc 0 r, ∀ x ∈ Icc a b,
      ∀ᶠ p in 𝓝 (ξ,t,x), P p := by
  let S := ({0} : Set (Vec q)) ×ˢ ({0} : Set ℝ) ×ˢ Icc a b
  have hc : IsCompact S := isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have hs : S ⊆ interior {p | P p} := by
    rintro ⟨ξ,t,x⟩ ⟨(rfl : ξ = 0),(rfl : t = 0),hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨r,hr,hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hs
  refine ⟨r/2,half_pos hr,?_⟩
  intro ξ hξ t ht x hx
  apply mem_interior_iff_mem_nhds.mp
  apply hsub
  rw [Metric.mem_thickening_iff]
  refine ⟨(0,0,x),⟨rfl,rfl,hx⟩,?_⟩
  simp only [Prod.dist_eq,dist_self,Real.dist_eq t 0,sub_zero,abs_of_nonneg ht.1]
  exact max_lt ((Metric.mem_ball.mp hξ).trans (half_lt_self hr))
    (max_lt (ht.2.trans_lt (half_lt_self hr)) hr)

theorem Short.near (h : G.Short k a b) (hx : x ∈ Icc a b) (J : ℕ) :
    ∀ᶠ p : Args q in 𝓝 (0,0,x),
      Separated g (G.baseMat p.1 p.2.2) ∧ ∀ j ≤ J, G.Regular j p := by
  have hs := (h.2 x hx).2
  obtain ⟨_,hg,_,_,_,_,_,_,_,_,_,_,_,hA,hR,_,r,hr,hw⟩ := h.1
  have he (j : ℕ) : ∀ᶠ p in 𝓝 ((0 : Vec q),0,x), G.Regular j p :=
    regular_eventually hg hs (inversePair_iff.mp (hw _ (Metric.mem_ball_self hr) _ hx).1)
      (hR.eventually ⟨rfl,hx⟩) (hA.eventually ⟨rfl,rfl,hx⟩) j
  have hbase : ContinuousAt (fun p : Args q => G.baseMat p.1 p.2.2) (0,0,x) := by
    simp_rw [← G.transformed_zero 0]
    exact (he 0).self_of_nhds.full_smooth.continuousAt.comp (x := (0,0,x))
      (f := fun p : Args q => (p.1,(0:ℝ),p.2.2)) (by fun_prop)
  exact (Separated.eventually (A := fun p : Args q => G.baseMat p.1 p.2.2)
    (p := (0,0,x)) hs hbase).and
    ((eventually_all_finite (finite_Iic J)).mpr (fun j _ => he j))

end Graded
end ReturnLaws

