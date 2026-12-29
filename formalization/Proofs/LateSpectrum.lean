module

public import Statement
public import Proofs.LateRoot

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The unstable eigenvalue of the full physical linearization -/

namespace RightShift
open Polynomial
variable {n : ℕ} {A : Op n} {l : ℝ} {v : Vec n} {w : Row n}

/-- A right eigenvector and any normalized row suffice for the rank-one shift. -/
theorem rank_right (hv : A v = l • v) (hw : w v = 1) (t : ℝ) (ht : t ≠ l) :
    (mat (A - outer v w)).charpoly.eval t * (t-l) =
      (mat A).charpoly.eval t * (t-l+1) := by
  have hp : (t • (1:Op n)-A) * (1+(t-l)⁻¹ • outer v w) =
      t • 1-(A-outer v w) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,add_apply,sub_apply,smul_apply,outer,
      ContinuousLinearMap.smulRight_apply,show (1:Op n) = ContinuousLinearMap.id ℝ (Vec n) by rfl,
      ContinuousLinearMap.id_apply,map_add,map_smul,hv]
    have he : t*(t-l)⁻¹-l*(t-l)⁻¹ = 1 := by
      rw [← sub_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ht)]
    module_nf
    rw [← sub_mul,he,one_mul]
  have hh := congrArg mat hp
  simp only [mat_mul,mat_sub,mat_smul,mat_one,mat_add] at hh
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    mat_sub,← hh,Matrix.det_mul]
  have hd := det_rank_one v w (t-l)⁻¹
  rw [mat_add,mat_one,mat_smul,hw] at hd
  rw [hd]
  have hn := sub_ne_zero.mpr ht
  field_simp

theorem shift_cp (hv : A v = l • v) (hw : w v = 1) :
    cp (A-outer v w) * (X-C (l:ℂ)) = cp A * (X-C ((l:ℂ)-1)) := by
  have hh : (mat (A-outer v w)).charpoly * (X-C l) = (mat A).charpoly * (X-C (l-1)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite l).mono
    intro t ht
    simp only [Set.mem_ofPred_eq,eval_mul,eval_sub,eval_X,eval_C,sub_sub_eq_add_sub]
    rw [rank_right hv hw _ (ne_of_gt ht)]
    ring
  have he := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hh
  rw [cp,cp,Matrix.charpoly_map,Matrix.charpoly_map]
  simpa using he


theorem leader (hl : 0 < l) (hv : A v = l • v) (hw : w v = 1)
    (hb : Below (A-outer v w) 0) : Leader A l l := by
  have e := shift_cp hv hw
  constructor
  · have hn (B : Op n) : cp B ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hr : ¬IsRoot (cp (A-outer v w)) (l:ℂ) := fun h => by
      have := hb l h
      simpa using hl.not_gt this
    have hh := congrArg (rootMultiplicity (l:ℂ)) e
    rw [rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),
      rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),rootMultiplicity_eq_zero hr,
      rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C,ite_eq_left rfl,
      ite_eq_right (show (l:ℂ) ≠ l-1 by intro he; apply one_ne_zero (α := ℂ); linear_combination he)] at hh
    omega
  intro z hz hne
  have he := congrArg (eval z) e
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  rw [sub_self]
  exact hb z ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne))

end RightShift

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}

def ice (D : Feedback s) (x : ℝ) (y : Vec s) := D.field x y 0

theorem ice_smooth (h : D.Admissible fromU) :
    ContDiffAt ℝ ∞ (Function.uncurry (ice D)) (D.P.b,0) := by
  have ha := (h.regular.matrix_at h.regular.center).comp (D.P.b,(0:Vec s))
    (f := fun z => ((0:ℝ),z.1)) (by fun_prop)
  have hn := h.fieldN_smooth.comp (D.P.b,(0:Vec s))
    (f := fun z => ((z.1,(0:ℝ)),z.2)) (by fun_prop)
  exact (ha.clm_apply contDiffAt_snd).add hn

theorem ice_at (h : D.Admissible fromU) :
    ice D D.P.b 0 = 0 ∧ HasFDerivAt (ice D D.P.b) (D.P.A 0 D.P.b) 0 := by
  obtain ⟨hz,hf⟩ := h.vanish_near.self_of_nhds le_rfl
  have hn : DifferentiableAt ℝ (D.nonlin D.P.b 0) 0 :=
    (h.fieldN_smooth.comp (0:Vec s) (f := fun y => ((D.P.b,(0:ℝ)),y))
      (by fun_prop)).differentiableAt (by simp)
  have ha := (D.P.A 0 D.P.b).hasFDerivAt (x := 0) |>.add hn.hasFDerivAt
  change fderiv ℝ (D.nonlin D.P.b 0) 0 = 0 at hf
  rw [hf,add_zero] at ha
  refine ⟨?_,ha⟩
  change D.N D.P.b 0 0 = 0 at hz
  simp [ice,field,hz]

theorem ice_deriv (h : D.Admissible fromU) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Vec s => fderiv ℝ (ice D z.1) z.2) (D.P.b,0) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × Vec s => ice D z.1))
      ((D.P.b,0),0) :=
    (ice_smooth h).comp ((D.P.b,(0:Vec s)),(0:Vec s)) (f := fun z : (ℝ × Vec s) × Vec s => (z.1.1,z.2)) (by fun_prop)
  exact hh.fderiv contDiffAt_snd (by simp)

theorem tangent_smooth (h : G.Germ S) :
    ContDiffAt ℝ 1 (slice G.tangentY 0) (S.D.P.b,0) := by
  have hd := h.graph.fderiv_right (m := 1) (by norm_num)
  refine (hd.clm_apply (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))).congr_of_eventuallyEq ?_
  filter_upwards [h.graph.eventually (by simp)] with ⟨x,m⟩ hx
  exact (jac_m (hx.differentiableAt (by simp))).deriv

def shifted (G : Graph s) (S : Shot s) (z : Plane) :=
  fderiv ℝ (ice S.D z.1) (G.Y 0 z.1 z.2) -
    outer (G.tangentY 0 z.1 z.2) (S.D.l₀ z.1)

theorem Germ.shifted_stable (h : G.Germ S) :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), Below (G.shifted S z) 0 := by
  have hd := h.admissible
  have hn : 0 < s := hd.regular.1
  have hc : ContinuousAt (G.shifted S) (S.D.P.b,0) := by
    have hh := (ice_deriv hd).of_le (m := 1) (by simp)
    rw [← h.axis.self_of_nhds] at hh
    have hu := hh.comp (S.D.P.b,(0:ℝ)) (f := fun z : Plane => (z.1,G.Y 0 z.1 z.2))
      (contDiffAt_fst.prodMk (h.graph.of_le (m := 1) (by norm_num)))
    exact (hu.sub (cd_outer ((hd.row_smooth.of_le (m := 1) (by simp)).comp (S.D.P.b,(0:ℝ)) (f := Prod.fst) contDiffAt_fst)
      (tangent_smooth h))).continuousAt
  obtain ⟨z,hz,hb⟩ := absc_attained hn (G.shifted S (S.D.P.b,0))
  have hs : absc (G.shifted S (S.D.P.b,0)) < 0 := by
    rw [← hb]
    simp only [shifted,h.axis.self_of_nhds,h.tangent.self_of_nhds,(ice_at hd).2.fderiv] at hz
    exact hd.stable z hz
  filter_upwards [((absc_continuous hn).continuousAt.comp hc).eventually (gt_mem_nhds hs)]
    with q hq z hz
  exact (re_le_absc hz).trans_lt hq

theorem Positive.f_derivative (h : G.Positive S r x) (hm : m ∈ Icc (0:ℝ) r) :
    HasDerivAt (G.f S 0 x)
      (G.growth S x m + m^S.D.p*G.strength S x m) m := by
  have hd := (hasDerivAt_id' m).fun_mul (h.derivative hm)
  rw [one_mul,← mul_assoc,← pow_succ',Nat.sub_add_cancel h.order] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (f_zero G S x))

theorem Positive.unstable_eq (h : G.Positive S r x) (hx : S.D.P.b < x)
    (hr : G.Root S x (G.branch S x)) (hm : G.branch S x ≤ r) :
    G.unstable S x = (G.branch S x)^S.D.p * G.strength S x (G.branch S x) := by
  have hh : G.growth S x (G.branch S x) = 0 := hr.2.1
  rw [unstable,ite_eq_left hx,(h.f_derivative ⟨hr.1.le,hm⟩).deriv,hh,zero_add]

theorem Positive.unstable_pos (h : G.Positive S r x) (hx : S.D.P.b < x)
    (hr : G.Root S x (G.branch S x)) (hm : G.branch S x ≤ r) : 0 < G.unstable S x := by
  rw [h.unstable_eq hx hr hm]
  exact mul_pos (pow_pos hr.1 _) (h.strength_pos ⟨hr.1.le,hm⟩)

theorem Positive.unstable_h (h : G.Positive S r x) (hx : S.D.P.b < x)
    (hr : G.Root S x (G.branch S x)) (hm : G.branch S x ≤ r) :
    G.unstable S x = -(S.D.p:ℝ)*S.D.P.lam x + G.h S 0 x (G.branch S x) := by
  rw [h.unstable_eq hx hr hm,Graph.strength,Graph.h,pow_succ]
  linear_combination (S.D.p:ℝ)*hr.2.1

theorem Site.frozen_pair (h : G.Site S 0 x m J) :
    S.D.l₀ x (G.tangentY 0 x m) = 1 := by simpa [dual] using h.tangent_pair

theorem Site.eigenvector (h : G.Site S 0 x m J)
    (hn : DifferentiableAt ℝ (S.D.nonlin x 0) (G.Y 0 x m)) (hm : 0 < m)
    (he : G.f S 0 x m = 0) :
    fderiv ℝ (ice S.D x) (G.Y 0 x m) (G.tangentY 0 x m) =
      deriv (G.f S 0 x) m • G.tangentY 0 x m := by
  have hh := h.differentiated hm hn
  rw [he,show ((0:ℝ),(0:ℝ)) = (0:Plane) from rfl,map_zero,zero_add] at hh
  have hd : HasFDerivAt (ice S.D x) (S.D.P.A 0 x + S.D.current x 0 (G.Y 0 x m))
      (G.Y 0 x m) := (S.D.P.A 0 x).hasFDerivAt.add hn.hasFDerivAt
  rw [hd.fderiv,(h.f_deriv hm hn).deriv,hh]
  rfl

theorem Germ.spectrum (h : G.Germ S) :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), 0 < z.2 → G.f S 0 z.1 z.2 = 0 →
      ∀ l : ℝ, 0 < l → l = deriv (G.f S 0 z.1) z.2 →
      let A := fderiv ℝ (ice S.D z.1) (G.Y 0 z.1 z.2)
      let v := G.tangentY 0 z.1 z.2
      v ≠ 0 ∧ A v = l • v ∧ Leader A l l := by
  obtain ⟨_,_,_,_,hp⟩ := h.packet
  have ht : Tendsto (fun z : Plane => ((z.1,(0:ℝ)),G.Y 0 z.1 z.2))
      (𝓝 (S.D.P.b,0)) (𝓝 ((S.D.P.b,0),0)) := by
    rw [← h.axis.self_of_nhds]
    exact (continuousAt_fst.prodMk continuousAt_const).prodMk h.graph.continuousAt
  have hd := (h.admissible.fieldN_smooth.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [h.shifted_stable,slab_zero hp,ht.eventually hd]
    with ⟨x,m⟩ hs hw hn hm he l hl hder
  have hu : DifferentiableAt ℝ (S.D.nonlin x 0) (G.Y 0 x m) :=
    (hn.comp (G.Y 0 x m) (f := fun y => ((x,(0:ℝ)),y)) (by fun_prop)).differentiableAt one_ne_zero
  have hv := hw.site.eigenvector hu hm he
  rw [← hder] at hv
  have hw' := hw.site.frozen_pair
  refine ⟨?_,hv,RightShift.leader hl hv hw' hs⟩
  intro hz
  rw [hz,map_zero] at hw'
  exact zero_ne_one hw'

end Graph
end ReturnLaws
