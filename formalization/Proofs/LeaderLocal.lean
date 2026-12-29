module

public import Statement
public import Proofs.LeaderAxis

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Local persistence and smooth dependence at a real simple leading eigenvalue -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n : ℕ} {A B : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}

theorem Below.iff_absc (hn : 0 < n) : Below A l ↔ absc A < l := by
  obtain ⟨z,hz,he⟩ := absc_attained hn A
  exact ⟨fun h => he ▸ h z hz, fun h _ hu => (re_le_absc hu).trans_lt h⟩

theorem Leader.dim (h : Leader A l γ) : 0 < n :=
  (cp_card A) ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨_,(cp_root _ _).mpr h.root⟩

namespace Leader

def equation (w : Row n) (z : Op n × Vec n × ℝ) :=
  (z.1 z.2.1 - z.2.2 • z.2.1,w z.2.1)

theorem equation_smooth (w : Row n) : ContDiff ℝ ∞ (equation w) := by
  unfold equation
  fun_prop

theorem nonsingular (hl : Leader A l 0) (hp : EigenLine A l v w) :
    (fderiv ℝ (equation w) (A,v,l) ∘L ContinuousLinearMap.inr ℝ (Op n) (Vec n × ℝ)).IsInvertible := by
  have he : HasFDerivAt (fun z => equation w (A,z))
      (fderiv ℝ (equation w) (A,v,l) ∘L ContinuousLinearMap.inr ℝ (Op n) (Vec n × ℝ)) (v,l) :=
    ((equation_smooth w).differentiable (by simp) _).hasFDerivAt.comp (v,l) (f := fun z => (A,z))
      ((hasFDerivAt_const A (v,l)).prodMk (hasFDerivAt_id _))
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (v,l))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (v,l))
  have hd := ((A.hasFDerivAt.comp (v,l) hf).sub (hs.smul hf)).prodMk (w.hasFDerivAt.comp (v,l) hf)
  rw [he.unique hd]
  apply Reduction.invertible_of_trivial_kernel
  rintro ⟨x,t⟩ hx
  change (A x - (l • x + t • v),w x) = (0,0) at hx
  obtain ⟨hx,hw⟩ := Prod.mk.inj hx
  have hw' : w (A x) = l * w x := DFunLike.congr_fun hp.2.1 x
  have ht := congrArg w hx
  simp [hw',hw,hp.2.2] at ht
  subst t
  have hy := hp.rigid hl (r := x) (by simpa using sub_eq_zero.mp hx)
  simp [hw] at hy
  exact Prod.ext hy rfl


theorem solve (hl : Leader A l 0) (hp : EigenLine A l v w) :
    ∃ f : Op n → Vec n × ℝ, f A = (v,l) ∧ ContDiffAt ℝ ∞ f A ∧
      ∀ᶠ B in 𝓝 A, B (f B).1 = (f B).2 • (f B).1 ∧ w (f B).1 = 1 := by
  have hc := (equation_smooth w).contDiffAt (x := (A,v,l))
  have hi := hl.nonsingular hp
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with B he
  simp only [equation,hp.1,hp.2.2,sub_self,Prod.mk.injEq,sub_eq_zero] at he
  exact he

theorem branch (hl : Leader A l 0) (hp : EigenLine A l v w) :
    ∃ γ > 0, ∃ f : Op n → Vec n × Row n, f A = (v,w) ∧ ContDiffAt ℝ ∞ f A ∧
      ContDiffAt ℝ ∞ (absc (n := n)) A ∧
      ∀ᶠ B in 𝓝 A, Leader B (absc B) γ ∧ EigenLine B (absc B) (f B).1 (f B).2 := by
  obtain ⟨z,hz,hd,hh⟩ := hl.solve hp
  let D := fun B => damp B (z B).2 (z B).1 w
  have he : D A = damp A l v w := by simp only [D,hz]
  have hc : ContDiffAt ℝ ∞ D A := by
    dsimp [D,damp,outer]
    exact (contDiffAt_id.sub ((ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n) w).contDiff.contDiffAt.comp A hd.fst)).sub (hd.snd.smul contDiffAt_const)
  have hb : Below (D A) 0 := he ▸ hl.damped hp
  obtain ⟨r,hr,hr'⟩ := exists_between ((Below.iff_absc hl.dim).mp hb)
  have ht := ((absc_continuous hl.dim).continuousAt.comp hc.continuousAt).eventually (gt_mem_nhds hr)
  have hg := neg_pos.mpr hr'
  have hu : ∀ᶠ B in 𝓝 A, Leader B (z B).2 (-r) := by
    filter_upwards [ht,hh] with B hB hz'
    apply RightShift.leader_of_damp hz'.1 hz'.2 hg.le
    rw [neg_neg,Below.iff_absc hl.dim]
    exact hB
  have ha : absc =ᶠ[𝓝 A] fun B => (z B).2 :=
    hu.mono fun _ h => (h.weaken hg.le).absc_eq
  let f := fun B => ((z B).1,partner B (z B).2 (z B).1 w)
  refine ⟨-r,hg,f,?_,?_,hd.snd.congr_of_eventuallyEq ha,?_⟩
  · simp only [f,hz,hp.unique hl (hl.has_partner hp.1 hp.2.2)]
  · have hi : ContDiffAt ℝ ∞ (fun B => (D B).inverse) A :=
      hb.invertible.contDiffAt_map_inverse.comp A hc
    exact hd.fst.prodMk (contDiffAt_const.clm_comp hi).neg
  filter_upwards [hh,hu,ha] with B hB h heq
  rw [heq]
  exact ⟨h,(h.weaken hg.le).has_partner hB.1 hB.2⟩


theorem smooth (hl : Leader A l 0) : ContDiffAt ℝ ∞ (absc (n := n)) A := by
  obtain ⟨v,w,hp⟩ := hl.pair
  obtain ⟨_,_,_,_,_,hc,_⟩ := hl.branch hp
  exact hc

theorem gap (hl : Leader A l 0) :
    ∃ γ > 0, ∀ᶠ B in 𝓝 A, Leader B (absc B) γ := by
  obtain ⟨v,w,hp⟩ := hl.pair
  obtain ⟨γ,hg,_,_,_,_,hh⟩ := hl.branch hp
  exact ⟨γ,hg,hh.mono fun _ h => h.1⟩

theorem unit_branch (hl : Leader A l 0) (hp : UnitLine A l v w) :
    ∃ γ > 0, ∃ f : Op n → Vec n × Row n, f A = (v,w) ∧ ContDiffAt ℝ ∞ f A ∧
      ∀ᶠ B in 𝓝 A, Leader B (absc B) γ ∧ UnitLine B (absc B) (f B).1 (f B).2 := by
  obtain ⟨γ,hγ,z,hz,hd,_,hh⟩ := hl.branch hp.1
  let f := fun B => (‖(z B).1‖⁻¹ • (z B).1,‖(z B).1‖ • (z B).2)
  refine ⟨γ,hγ,f,by simp only [f,hz,hp.2,inv_one,one_smul],?_,
    hh.mono fun _ h => ⟨h.1,h.2.normalize⟩⟩
  have hn : (z A).1 ≠ 0 := by rw [hz]; exact hp.1.ne
  have hc := hd.fst.norm ℝ hn
  exact ((hc.inv (norm_ne_zero_iff.mpr hn)).smul hd.fst).prodMk (hc.smul hd.snd)

end Leader
end ReturnLaws
