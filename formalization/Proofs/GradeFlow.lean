module

public import Statement
public import Proofs.GradeLower
public import Proofs.PassageRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact differentiation of the physical evolution in the moving basis -/

section
variable {n : ℕ} {A T : ℝ → Op n} {y : ℝ → Vec n} {I : Set ℝ} {x e r : ℝ}

theorem inv_deriv (ht : DifferentiableAt ℝ T x) (hi : (T x).IsInvertible) :
    HasDerivAt (fun u => (T u).inverse)
      (-((T x).inverse * deriv T x * (T x).inverse)) x := by
  let U := fun u => (T u).inverse
  have hu : DifferentiableAt ℝ U x :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp x ht
  have hd := ht.hasDerivAt.mul hu.hasDerivAt
  have he : (T * U) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [ht.continuousAt.eventually hi.eventually_nhds] with u huv
    exact (inversePair_iff.mpr huv).1
  have hz := hd.unique ((hasDerivAt_const x (1 : Op n)).congr_of_eventuallyEq he)
  have hv := congrArg (fun B : Op n => (T x).inverse * B) hz
  simp only [mul_add,← mul_assoc,(inversePair_iff.mpr hi).2,one_mul,mul_zero] at hv
  have hw := eq_neg_of_add_eq_zero_right hv
  exact hw ▸ hu.hasDerivAt

theorem InversePair.undo {P Q : Op n} (h : InversePair P Q) (z : Vec n) :
    P (Q z) = z := by rw [← mul_apply_eq_comp,h.1,one_apply_eq_self]

theorem InversePair.back {P Q : Op n} (h : InversePair P Q) (z : Vec n) :
    Q (P z) = z := by rw [← mul_apply_eq_comp,h.2,one_apply_eq_self]

theorem moved_deriv (he : 0 < e) (ht : DifferentiableAt ℝ T x) (hi : (T x).IsInvertible)
    (hy : HasDerivWithinAt y ((1/e) • (A x (y x) - r • y x)) I x) :
    HasDerivWithinAt (fun u => (T u).inverse (y u))
      ((1/e) • (moved A T e x ((T x).inverse (y x)) - r • (T x).inverse (y x))) I x := by
  apply ((inv_deriv ht hi).hasDerivWithinAt.clm_apply hy).congr_deriv
  rw [moved,neg_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    mul_apply_eq_comp,sub_apply,mul_apply_eq_comp,(inversePair_iff.mpr hi).undo,smul_apply,
    map_smul,map_sub,map_smul,map_sub,map_smul,smul_sub,smul_sub,smul_smul]
  rw [smul_sub,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  abel


theorem Evolves.restrict {a b c d : ℝ} (h : Evolves A e a b) (hs : Icc c d ⊆ Icc a b) :
    Evolves A e c d := by
  intro s hs'
  refine ⟨h.self (hs hs'),?_⟩
  intro x hx
  have hh := (h s (hs hs')).2 x (hs hx)
  exact ⟨hh.1,hh.2.1.mono hs,fun _ ht => hh.2.2 _ (hs ht)⟩

theorem normEvol_vector {a b s : ℝ} {f : ℝ → ℝ} (hA : Evolves A e a b)
    (hg : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (z : Vec n) :
    HasDerivWithinAt (fun t => normEvol A f e t s z)
      ((1/e) • (A x (normEvol A f e x s z) - f x • normEvol A f e x s z)) (Icc a b) x := by
  apply ((normEvol_forward hA hg hx hs).clm_apply
    (hasDerivWithinAt_const x (Icc a b) z)).congr_deriv
  rw [map_zero,add_zero,smul_apply,mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self]

end

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def frame (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  G.frameAt (gradeOrder k) (S.ξ,S.e,x)

def gen (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :=
  moved (G.A S.ξ S.e) (G.frame k S) S.e x

theorem gen_eq (G : Graded n g q) (k : ℕ) (S : Scale q) (x : ℝ) :
    G.gen k S x = G.transformed (gradeOrder k) (S.ξ,S.e,x) := by
  have h : G.frame k S = basis g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) S.e :=
    funext fun _ => rfl
  rw [gen,h,transformed,full]

structure Physical (G : Graded n g q) (k : ℕ) (a b : ℝ) (S : Scale q) : Prop where
  tiny : Tiny S
  valid : Valid g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) a b S.e
  evolves : Evolves (G.A S.ξ S.e) S.e a b
  regular : ∀ x ∈ Icc a b, G.Regular (gradeOrder k) (S.ξ,S.e,x)
  rate : ContinuousOn (G.rate (gradeOrder k) S) (Icc a b)

theorem Short.physical (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ S in G.scales k ζ L, G.Physical k a b S := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hA,_⟩ := hs.1
  obtain ⟨r,hr',hh⟩ := tube_args (P := fun p => ContDiffAt ℝ ∞ G.generator p)
    (fun _ hx => hA.eventually ⟨rfl,rfl,hx⟩)
  filter_upwards [hs.tiny hr,hs.reduce ζ L (gradeOrder k),hs.all_regular (gradeOrder k) ζ L,
    (G.scale_xi k ζ L).eventually (ball_mem_nhds _ hr'),
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr')]
    with S hS hv hh' hξ he
  have hb (x) (hx : x ∈ Icc a b) := hh' x hx S.e ⟨hS.eps.le,le_rfl⟩
  refine ⟨hS,hv,evolves_of_continuous ?_ _,hb,?_⟩
  · intro x hx
    have hc := (hh _ hξ _ ⟨hS.eps.le,he.le⟩ _ hx).self_of_nhds.continuousAt
    exact (hc.comp (x := x) (f := fun t => (S.ξ,S.e,t)) (by fun_prop)).continuousWithinAt
  intro x hx
  have hc := ((hh' _ hx _ ⟨le_rfl,hS.eps.le⟩).reduced_smooth S.e).continuousAt
  exact ((absc_continuous G.dim_pos).continuousAt.comp
    (hc.comp (x := x) (f := fun t => (S.ξ,S.e,t)) (by fun_prop))).continuousWithinAt

theorem Physical.inv (hp : G.Physical k a b S) (hx : x ∈ Icc a b) :
    InversePair (G.frame k S x) (G.frame k S x).inverse :=
  inversePair_iff.mpr (hp.regular x hx).invertible

theorem Physical.plus (hp : G.Physical k a b S) (hab : a ≤ b) (R C : ℝ) :
    IntervalIntegrable (G.plusRate k R C S) volume a b :=
  plus_integrable hp.tiny.pos (hp.rate.intervalIntegrable_of_Icc hab) R C


def path (G : Graded n g q) (k : ℕ) (S : Scale q) (f : ℝ → ℝ) (s : ℝ)
    (z : Vec n) (t : ℝ) :=
  (G.frame k S (S.x G.c t)).inverse (G.V S f (S.x G.c t) (S.x G.c s) z)

def Path (G : Graded n g q) (k : ℕ) (S : Scale q) (f : ℝ → ℝ) (u v : ℝ)
    (Y : ℝ → Vec n) :=
  ∀ t ∈ Icc u v, HasDerivWithinAt Y ((1/(S.η*S.α)) •
    (G.gen k S (S.x G.c t) (Y t) - f (S.x G.c t) • Y t)) (Icc u v) t

theorem x_deriv (S : Scale q) (c t : ℝ) : HasDerivAt (S.x c) S.α t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul S.α).const_add c

theorem t_x (ha : 0 < S.α) (c t : ℝ) : S.t c (S.x c t) = t := by
  rw [Scale.x,Scale.t,add_sub_cancel_left,mul_div_cancel_left₀ _ ha.ne']

theorem x_t (ha : 0 < S.α) (c x : ℝ) : S.x c (S.t c x) = x := by
  rw [Scale.x,Scale.t,mul_div_cancel₀ _ ha.ne',add_sub_cancel]

theorem x_mono (ha : 0 < S.α) (c : ℝ) : StrictMono (S.x c) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h ha) _

theorem path_deriv {T A : ℝ → Op n} {X : ℝ → Vec n} {c : ℝ}
    (hS : Tiny S) (hd : DifferentiableAt ℝ T (S.x c t))
    (hi : (T (S.x c t)).IsInvertible) (hu : MapsTo (S.x c) (Icc u v) (Icc a b))
    (hy : HasDerivWithinAt X ((1/S.e) •
      (A (S.x c t) (X (S.x c t)) - r • X (S.x c t))) (Icc a b) (S.x c t)) :
    HasDerivWithinAt (fun s => (T (S.x c s)).inverse (X (S.x c s))) ((1/(S.η*S.α)) •
      (moved A T S.e (S.x c t) ((T (S.x c t)).inverse (X (S.x c t))) -
        r • (T (S.x c t)).inverse (X (S.x c t)))) (Icc u v) t := by
  have he := hS.eps
  have ha := hS.pos
  have h : S.α * (1/S.e) = 1/(S.η*S.α) := by unfold Scale.η; field_simp
  have hv := moved_deriv he hd hi hy
  exact ((hv.scomp t (x_deriv S c t).hasDerivWithinAt hu).congr_deriv
    (by rw [smul_smul,h]))

theorem Physical.path (hp : G.Physical k a b S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : S.x G.c s ∈ Icc a b)
    (hu : MapsTo (S.x G.c) (Icc u v) (Icc a b)) (z : Vec n) :
    G.Path k S f u v (G.path k S f s z) := by
  intro t ht
  have hx := hu ht
  have hd := hp.regular _ hx
  simp only [Graded.path,gen,V]
  exact path_deriv (a := a) (b := b) (u := u) (v := v) (c := G.c) (S := S) (T := G.frame k S) (A := G.A S.ξ S.e)
    (X := fun u => normEvol (G.A S.ξ S.e) f S.e u (S.x G.c s) z)
    (r := f (S.x G.c t)) (t := t) hp.tiny hd.diff_x hd.invertible hu
    (normEvol_vector hp.evolves hf hx hs z)

theorem Physical.start (hp : G.Physical k a b S) (hs : S.x G.c s ∈ Icc a b)
    (f : ℝ → ℝ) (z : Vec n) :
    G.path k S f s (G.frame k S (S.x G.c s) z) s = z := by
  rw [Graded.path,V,normEvol,intervalIntegral.integral_same,neg_zero,zero_div,Real.exp_zero,
    one_smul,hp.evolves.self hs,one_apply_eq_self,(hp.inv hs).back]

end Graded
end ReturnLaws

