module

public import Statement
public import Proofs.ShiftedFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Change of reference parameters by a quadratic exponential -/

theorem pair_deriv {u v : ℝ → ℂ} {p q : ℂ} {x : ℝ} {S : Set ℝ}
    (hu : HasDerivWithinAt u p S x) (hv : HasDerivWithinAt v q S x) :
    HasDerivWithinAt (fun t => pair (u t) (v t)) (pair p q) S x := by
  have hp (a b : ℂ) : pair a b = a • pair 1 0 + b • pair 0 1 := by
    apply planes_ext <;> simp
  rw [hp p q,show (fun t => pair (u t) (v t)) = (fun t => u t • pair 1 0 + v t • pair 0 1) from
    funext fun t => hp (u t) (v t)]
  exact (hu.smul_const _).fun_add (hv.smul_const _)

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
local notation "J" => Icc (-2:ℝ) 5
variable {p a d b c : ℂ} {B C : Track} {Y : ℝ → Planes}

def gauge (d b c s : ℂ) := d * (s^2 / 2) - I*b*s + c

def twist (D : Oscillator) (d b c : ℂ) : Oscillator :=
  ⟨fun s => D.B s * exp (gauge d b c s),fun s => D.C s * exp (-gauge d b c s)⟩

def adjust (d b c : ℂ) (Y : ℝ → Planes) (s : ℝ) :=
  pair (Y s 0) (exp (gauge d b c s) * Y s 1)

theorem gauge_deriv (d b c s : ℂ) : HasDerivAt (gauge d b c) (d*s-I*b) s := by
  have h := hasDerivAt_id' s
  convert ((((h.fun_pow 2).div_const 2).const_mul d).fun_sub
    (h.const_mul (I*b))).add_const c using 1
  · rfl
  norm_num

theorem OnLine.adjusted (h : (D.twist d b c).OnLine p a Y) :
    D.OnLine (p+d) (a+b) (adjust d b c Y) := by
  refine ⟨by simp [adjust,h.1],?_⟩
  intro t ht
  have h₁ := planes_coord (h.2 t ht) 0
  have h₂ := planes_coord (h.2 t ht) 1
  rw [pair_fst] at h₁
  rw [pair_snd] at h₂
  have hd : HasDerivWithinAt (fun t : ℝ => gauge d b c t) (d*t-I*b) J t := by
    simpa only [mul_one,Function.comp_def] using
      (gauge_deriv d b c t).comp_hasDerivWithinAt t (complex_var t J)
  unfold adjust
  rw [pair_fst,pair_snd]
  convert pair_deriv h₁ (hd.cexp.fun_mul h₂) using 1
  unfold twist
  dsimp only
  congr 1
  · ring
  · have he : exp (gauge d b c t) * exp (-gauge d b c t) = 1 := by
      rw [← exp_add,add_neg_cancel,exp_zero]
    linear_combination -D.C t * Y t 0 * he

theorem tracks.twist_eq (ht : tracks B C D) (h : (D.twist d b c).Slice M)
    (he : 0 < e) (hp : p = (1/e:ℂ)+d) (ha : a = (1/e:ℂ)*ν+b) :
    evolve B C p a 5 =
      pair ((D.twist d b c).shifted e ν 4 0)
        (exp (gauge d b c 5) * (D.twist d b c).shifted e ν 4 1) := by
  rw [hp,ha]
  have hh := ht.unique (h.onLine he ν).adjusted (show (5:ℝ) ∈ J by constructor <;> norm_num)
  norm_num only [adjust,ofReal_ofNat,show (5:ℝ)-1 = 4 by norm_num] at hh
  exact hh

theorem HolomorphicOnZone.twist (h : D.HolomorphicOnZone) (d b c : ℂ) :
    (D.twist d b c).HolomorphicOnZone := by
  obtain ⟨U,ho,hu,hB,hC⟩ := h
  refine ⟨U,ho,hu,hB.mul ?_,hC.mul ?_⟩ <;> unfold gauge <;> fun_prop

theorem smooth_last {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {f : P × ℂ → ℂ} {x : P × ℂ} (hf : ContDiffAt ℂ ∞ f x) :
    ContDiffAt ℂ ∞ (fun y : P × ℂ => deriv (fun t => f (y.1,t)) y.2) x := by
  let H := fun y : P × ℂ => fun s : ℂ => f (y.1,s)
  have hh : ContDiffAt ℂ ∞ (Function.uncurry H) (x,x.2) :=
    hf.comp (x,x.2) (g := f) (f := fun q : (P × ℂ) × ℂ => (q.1.1,q.2)) (by fun_prop)
  have hd := ContDiffAt.fderiv (f := H) (g := Prod.snd) (m := ∞) hh (by fun_prop) (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℂ)))

theorem HolomorphicOnZone.twisted_bound (h : D.HolomorphicOnZone) (K : ℝ) :
    ∃ M, 1 ≤ M ∧ ∀ d b c : ℂ, ‖d‖ ≤ K → ‖b‖ ≤ K → ‖c‖ ≤ K → (D.twist d b c).JetBound M := by
  let B := fun x : (ℂ × ℂ × ℂ) × ℂ => (D.twist x.1.1 x.1.2.1 x.1.2.2).B x.2
  let C := fun x : (ℂ × ℂ × ℂ) × ℂ => (D.twist x.1.1 x.1.2.1 x.1.2.2).C x.2
  let T := fun (f : (ℂ × ℂ × ℂ) × ℂ → ℂ) (x : (ℂ × ℂ × ℂ) × ℂ) => deriv (fun s => f (x.1,s)) x.2
  let S := Metric.closedBall (0:(ℂ × ℂ × ℂ)) K ×ˢ zone
  have hs : IsCompact S := (isCompact_closedBall _ _).prod zone_compact
  have hc : ContinuousOn (fun x => ((B x,C x),((T B x,T C x),T (T C) x))) S := by
    obtain ⟨U,ho,hu,hB,hC⟩ := h
    intro x hx
    have hp := ho.mem_nhds (hu hx.2)
    have hb : ContDiffAt ℂ ∞ B x :=
      ((hB.contDiffOn (n := ∞) ho).contDiffAt hp |>.comp x
        (f := Prod.snd) (by fun_prop)).mul (by unfold gauge; fun_prop)
    have hc : ContDiffAt ℂ ∞ C x :=
      ((hC.contDiffOn (n := ∞) ho).contDiffAt hp |>.comp x
        (f := Prod.snd) (by fun_prop)).mul (by unfold gauge; fun_prop)
    have hb' : ContDiffAt ℂ ∞ (T B) x := smooth_last hb
    have hc' : ContDiffAt ℂ ∞ (T C) x := smooth_last hc
    have hc'' : ContDiffAt ℂ ∞ (T (T C)) x := smooth_last hc'
    exact ((hb.prodMk hc).prodMk ((hb'.prodMk hc').prodMk hc'')).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 1 M,le_max_left _ _,fun d b c hd hb hc =>
    ⟨h.twist _ _ _,le_max_left _ _,?_⟩⟩
  intro s hs'
  have hm : ((d,b,c),s) ∈ S := by
    refine ⟨?_,hs'⟩
    simpa [Metric.mem_closedBall,Prod.norm_def] using And.intro hd (And.intro hb hc)
  have hl := (hM _ hm).trans (le_max_right 1 M)
  simp only [Prod.norm_def,max_le_iff,and_assoc] at hl
  exact hl

end Oscillator
end ReturnLaws
