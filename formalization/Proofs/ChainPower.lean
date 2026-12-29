module

public import Statement
public import Proofs.GradeAction
public import Proofs.GradeScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integer powers on the common signed-chain and window scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}
def rootParam (k : ℕ) (e : ℝ) := e ^ (1/(k:ℝ))

theorem rootParam_pos (k : ℕ) (he : 0 < e) : 0 < rootParam k e := Real.rpow_pos_of_pos he _

theorem rootParam_eq (hk : 0 < k) (he : 0 < e) : rootParam k e ^ k = e := by
  rw [rootParam,one_div,Real.rpow_inv_natCast_pow he.le hk.ne']

theorem rootParam_tendsto (hk : 0 < k) : Tendsto (rootParam k) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : (0:ℝ) < 1/k := by positivity
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (Real.continuous_rpow_const hp.le).tendsto 0
    rw [Real.zero_rpow hp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ScaleLimit.pos.mono (fun _ he => rootParam_pos k he)

def powered (k m : ℕ) (r : ℝ) : Scale 0 := ⟨r^k,r^m,0⟩

theorem powered_eq (hk : 0 < k) (m : ℕ) (he : 0 < e) :
    powered k m (rootParam k e) = chainScale k m e := by
  rw [powered,rootParam_eq hk he,chainScale,rootParam,← Real.rpow_mul_natCast he.le,
    exponent,one_div,inv_mul_eq_div]

theorem powered_eta (hm : 2*m < k) (hr : 0 < r) : (powered k m r).η = r^(k-2*m) := by
  simp only [Scale.η,powered,← pow_mul,mul_comm m 2,pow_sub₀ _ hr.ne' hm.le,div_eq_mul_inv]

theorem powered_small {P : Scale 0 → Prop} (hk : 0 < k) (h : Small fun r => P (powered k m r)) :
    Small fun e => P (chainScale k m e) := by
  filter_upwards [ScaleLimit.pos,(rootParam_tendsto hk).eventually h] with e he hh
  rwa [powered_eq hk m he] at hh

def jetVal (G : Graded n g 0) (J l : ℕ) (i p : Fin g) (x : ℝ) :=
  mat (G.jet J l (0,x)) i p

def degree (G : Graded n g 0) (k m l : ℕ) (i p : Fin g) :=
  l*k + m*G.excess i p - m*G.count i p

/-- On a full local interval each lower power has zero coefficient. -/
structure Powers (G : Graded n g 0) (k m J : ℕ) (a b : ℝ) : Prop where
  short : G.Short k a b
  start : 1 ≤ m
  slow : 2*m < k
  vanish : ∀ i p, ∀ l ∈ Ioc 0 J, l*k < m*G.count i p →
    ∀ x ∈ Icc a b, G.jetVal J l i p x = 0

theorem Short.powers (hs : G.Short k a b) (hk : 3 ≤ k) (J : ℕ) : G.Powers k 1 J a b := by
  refine ⟨hs,le_rfl,by omega,?_⟩
  intro i p l hl h
  rw [one_mul] at h
  exact False.elim ((hs.count_le i p).not_gt ((Nat.le_mul_of_pos_left k hl.1).trans_lt h))

theorem Chain.powers {G : Graded n k 0} (hc : G.Chain m a b) :
    G.Powers k m (chainOrder k m) a b := by
  obtain ⟨hk,hm,hs,ht,_,he,_,h⟩ := hc
  refine ⟨ht,hm,hs,?_⟩
  intro i p l hl hlk x hx
  have hk' : k ≤ l*k := Nat.le_mul_of_pos_left _ hl.1
  have hlt : p < i := by
    by_contra hn
    have hy : G.count i p ≤ 1 := by
      rw [count,he,he]
      change ¬p.val < i.val at hn
      omega
    have hu := Nat.mul_le_mul_left m hy
    omega
  by_cases hpair : (i,p) = (G.hi,G.lo)
  · have hle := Nat.mul_le_mul_left m (ht.count_le i p)
    have hlm : l < m := lt_of_mul_lt_mul_right (hlk.trans_le hle) (by omega)
    simp only [Prod.mk.injEq] at hpair
    rw [hpair.1,hpair.2]
    exact (h x hx).2.2.1 l ⟨hl.1,hlm⟩
  have hcnt : G.count i p = i.val-p.val+1 := by
    rw [count,he,he]
    change p.val < i.val at hlt
    omega
  exact (h x hx).2.2.2 i p hlt hpair l hl (by rw [← hcnt]; exact hlk.le)


def loading (G : Graded n g 0) (k m J : ℕ) (r x : ℝ) (i p : Fin g) :=
  ∑ j ∈ Finset.range J, r ^ G.degree k m (j+1) i p * G.jetVal J (j+1) i p x

/-- The exact regular expression in independent variables r and x. -/
def moving (G : Graded n g 0) (k m J : ℕ) (r x : ℝ) :=
  G.upper (r^m) x + op (G.loading k m J r x)

def innerModel (G : Graded n g 0) (k m J : ℕ) (r t : ℝ) :=
  let x := G.c + r^m*t
  t • G.D₀ x + G.moving k m J r x

def modelLimit (G : Graded n g 0) (k m J : ℕ) := G.innerModel k m J 0

theorem star_diff_entries (G : Graded n g 0) (J : ℕ) (e x : ℝ) (i p : Fin g) :
    mat (G.star J 0 e x - G.star J 0 0 x) i p =
      ∑ j ∈ Finset.range J, e^(j+1) * G.jetVal J (j+1) i p x := by
  unfold star polynomial trunc
  rw [Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [pow_zero,one_smul,zero_pow (Nat.succ_ne_zero _),op_zero_smul,Finset.sum_const_zero,
    zero_add,add_sub_cancel_right]
  simp only [mat,map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,jetVal,jet]

theorem Powers.scale_jet (hp : G.Powers k m J a b) (hr : 0 < r) (hx : x ∈ Icc a b)
    (hl : l ∈ Ioc 0 J) (i p : Fin g) :
    G.entryScale (r^m) i p * ((r^k)^l * G.jetVal J l i p x) =
      r ^ G.degree k m l i p * G.jetVal J l i p x := by
  by_cases h : l*k < m*G.count i p
  · rw [hp.vanish i p l hl h x hx,mul_zero,mul_zero,mul_zero]
  have hy : m*G.count i p ≤ l*k + m*G.excess i p := by omega
  rw [← mul_assoc,entryScale,degree,pow_sub₀ _ hr.ne' hy,pow_add,← pow_mul,← pow_mul,
    ← pow_mul,mul_comm k l,div_eq_mul_inv]
  ring

theorem Powers.scale_diff (hp : G.Powers k m J a b) (hr : 0 < r) (hx : x ∈ Icc a b)
    (i p : Fin g) :
    G.entryScale (r^m) i p * mat (G.star J 0 (r^k) x - G.star J 0 0 x) i p =
      G.loading k m J r x i p := by
  rw [star_diff_entries,Finset.mul_sum,loading]
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact hp.scale_jet hr hx (show j+1 ∈ Ioc 0 J from ⟨by omega,Finset.mem_range.mp hj⟩) i p

theorem Powers.scaled (hp : G.Powers k m J a b) (hr : 0 < r) (hx : G.c + r^m*t ∈ Icc a b) :
    G.F J (powered k m r) (r^k) t = G.innerModel k m J r t := by
  let x := G.c + r^m*t
  have hg := hp.short.shape hx
  have he : G.star J 0 (r^k) x - G.lc • 1 =
      (r^m*t) • G.D₀ x + G.U x + (G.star J 0 (r^k) x - G.star J 0 0 x) := by
    rw [star_zero,hg.1,add_sub_cancel_left]
    dsimp only [x]
    abel
  apply mat_injective
  ext i p
  change mat ((1/r^m) • ((G.weights (r^m)).inverse *
    (G.star J 0 (r^k) x - G.lc • 1) * G.weights (r^m))) i p =
    mat (t • G.D₀ x + G.moving k m J r x) i p
  rw [weighted_entry _ (by positivity),he,moving]
  dsimp only [x]
  simp only [mat_add,Matrix.add_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,
    mul_add,hg.scale_diag (pow_pos hr _) i p t,hg.scale_upper _ i p,
    hp.scale_diff hr hx i p,mat_op,Matrix.of_apply,add_assoc]


theorem Short.jetVal_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (J l : ℕ) (i p : Fin g) :
    ContDiffAt ℝ ∞ (G.jetVal J l i p) x := by
  have hh := ((hs.near hx J).self_of_nhds.2 J le_rfl).jet_smooth l
  exact (matrixEntry_smooth i p).contDiffAt.comp x
    (hh.comp x (f := fun z => (0,z)) (by fun_prop))

theorem Short.loading_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (m J : ℕ)
    (r : ℝ) (i p : Fin g) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => G.loading k m J z.1 z.2 i p) (r,x) := by
  unfold loading
  exact ContDiffAt.sum (fun _ _ => (contDiffAt_fst.pow _).mul
    ((hs.jetVal_smooth hx _ _ i p).comp (r,x) contDiffAt_snd))

theorem Short.moving_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (m J : ℕ) (r : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (G.moving k m J)) (r,x) := by
  have hh := (Graded.upper_smooth (hs.upper_smooth.at_point hx) (r^m)).comp (r,x)
    (f := fun z : ℝ × ℝ => (z.1^m,z.2)) (by fun_prop)
  exact hh.add (array_smooth (hs.loading_smooth hx m J r))

theorem Short.inner_smooth (hs : G.Short k a b) (hx : G.c + r^m*t ∈ Icc a b) (J : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (G.innerModel k m J)) (r,t) := by
  have hd := (hs.diag_smooth.at_point hx).comp (r,t)
    (f := fun z : ℝ × ℝ => G.c + z.1^m*z.2) (by fun_prop)
  have hh := (hs.moving_smooth hx m J r).comp (r,t)
    (f := fun z : ℝ × ℝ => (z.1,G.c+z.1^m*z.2)) (by fun_prop)
  exact (contDiffAt_snd.smul hd).add hh

theorem Powers.limit_eq (hp : G.Powers k m J a b) (t : ℝ) :
    G.modelLimit k m J t = t • G.D₀ G.c + G.moving k m J 0 G.c := by
  simp only [modelLimit,innerModel,zero_pow (by have := hp.start; omega : m ≠ 0),
    zero_mul,add_zero]

end Graded
end ReturnLaws
