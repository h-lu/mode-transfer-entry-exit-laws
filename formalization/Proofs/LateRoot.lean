module

public import Statement
public import Proofs.LateFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The first nonzero frozen branch at even contact -/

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

def growth (G : Graph s) (S : Shot s) (x m : ℝ) := S.D.P.lam x + m^S.D.p * G.coeff S 0 x m

def strength (G : Graph s) (S : Shot s) (x m : ℝ) :=
  (S.D.p:ℝ)*G.coeff S 0 x m + m*deriv (G.coeff S 0 x) m

theorem f_zero (G : Graph s) (S : Shot s) (x m : ℝ) :
    G.f S 0 x m = m * G.growth S x m := by rw [f,rate,ite_eq_left rfl,growth]

theorem growth_deriv (hp : 1 ≤ S.D.p) (hc : DifferentiableAt ℝ (G.coeff S 0 x) m) :
    HasDerivAt (G.growth S x) (m^(S.D.p-1)*G.strength S x m) m := by
  apply (((hasDerivAt_id' m).pow S.D.p |>.fun_mul hc.hasDerivAt).const_add
    (S.D.P.lam x)).congr_deriv
  rw [strength,Pi.pow_apply,show m^S.D.p = m^(S.D.p-1)*m by rw [← pow_succ,
    Nat.sub_add_cancel hp]]
  ring

theorem strength_smooth (h : G.Germ S) :
    ContDiffAt ℝ 2 (fun z : Plane => G.strength S z.1 z.2) (S.D.P.b,0) := by
  let V := slice (G.coeff S) 0
  have hv : ContDiffAt ℝ (2+1:ℕ) V (S.D.P.b,0) := h.coefficient
  have hc := hv.of_le (m := 2) (by norm_num)
  have hd := Surface.partial_smooth (j := 2) hv
  apply (((contDiffAt_const (c := (S.D.p:ℝ))).mul hc).add
    (contDiffAt_snd.mul hd)).congr_of_eventuallyEq
  filter_upwards [hv.eventually (by simp)] with ⟨x,m⟩ hx
  have he : deriv (G.coeff S 0 x) m = partial₂ V (x,m) :=
    (partial_eq (hx.differentiableAt (by simp))).deriv
  simp only [strength,he]
  rfl

theorem strength_value (h : G.Germ S) : G.strength S S.D.P.b 0 = S.D.p*S.D.c := by
  rw [strength,h.leading,zero_mul,add_zero]

structure Positive (G : Graph s) (S : Shot s) (r x : ℝ) : Prop where
  radius : 0 < r
  order : 1 ≤ S.D.p
  pos : 0 < S.D.c
  smooth : ∀ m ∈ Icc (0:ℝ) r, ContDiffAt ℝ 3 (slice (G.coeff S) 0) (x,m)
  coeff : ∀ m ∈ Icc (0:ℝ) r, G.coeff S 0 x m ∈ Icc (S.D.c/2) (2*S.D.c)
  strength : ∀ m ∈ Icc (0:ℝ) r, G.strength S x m ∈ Icc (S.D.p*S.D.c/2) (2*S.D.p*S.D.c)

theorem Germ.positive (h : G.Germ S) (hc : 0 < S.D.c) :
    Small fun r => ∀ᶠ x in 𝓝 S.D.P.b, G.Positive S r x := by
  have hp := h.admissible.order
  have hp' : 0 < (S.D.p:ℝ) := Nat.cast_pos.mpr hp
  have ha : ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), G.coeff S 0 z.1 z.2 ∈ Icc (S.D.c/2) (2*S.D.c) := by
    apply h.coefficient.continuousAt.eventually
    rw [slice,h.leading]
    exact Icc_mem_nhds (half_lt_self hc) (by linarith)
  have hb : ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), G.strength S z.1 z.2 ∈
      Icc (S.D.p*S.D.c/2) (2*S.D.p*S.D.c) := by
    apply (strength_smooth h).continuousAt.eventually
    simp only [strength_value h]
    exact Icc_mem_nhds (half_lt_self (mul_pos hp' hc)) (by linarith only [mul_pos hp' hc])
  filter_upwards [ScaleLimit.pos,uniform_m (ha.and (hb.and
    (h.coefficient.eventually (by simp))))] with r hr hh
  filter_upwards [hh] with x hx
  have hs := Icc_subset_Icc_left (neg_nonpos.mpr hr.le) (b := r)
  exact ⟨hr,hp,hc,fun _ hm => (hx _ (hs hm)).2.2,fun _ hm => (hx _ (hs hm)).1,
    fun _ hm => (hx _ (hs hm)).2.1⟩


namespace Positive
variable (h : G.Positive S r x)
include h

theorem coeff_pos (hm : m ∈ Icc (0:ℝ) r) : 0 < G.coeff S 0 x m :=
  (half_pos h.pos).trans_le (h.coeff _ hm).1

theorem strength_pos (hm : m ∈ Icc (0:ℝ) r) : 0 < G.strength S x m :=
  (half_pos (mul_pos (Nat.cast_pos.mpr h.order) h.pos)).trans_le (h.strength _ hm).1

theorem cd (hm : m ∈ Icc (0:ℝ) r) : ContDiffAt ℝ 3 (G.coeff S 0 x) m :=
  (h.smooth m hm).comp m (f := fun t => (x,t)) (by fun_prop)

theorem derivative (hm : m ∈ Icc (0:ℝ) r) :
    HasDerivAt (G.growth S x) (m^(S.D.p-1)*G.strength S x m) m :=
  growth_deriv h.order ((h.cd hm).differentiableAt (by simp))

theorem mono : StrictMonoOn (G.growth S x) (Icc 0 r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (h.derivative ht).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(h.derivative (Ioo_subset_Icc_self ht)).deriv]
  exact mul_pos (pow_pos ht.1 _) (h.strength_pos (Ioo_subset_Icc_self ht))

theorem root (hm : m ∈ Ioc (0:ℝ) r) (he : G.growth S x m = 0) :
    G.Root S x m := by
  refine ⟨hm.1,he,?_⟩
  intro y hy
  exact (h.mono (show y ∈ Icc (0:ℝ) r from ⟨hy.1.le,hy.2.le.trans hm.2⟩)
    (Ioc_subset_Icc_self hm) hy.2).trans_eq he

theorem unique (hm : m ∈ Ioc (0:ℝ) r) (he : G.growth S x m = 0)
    (ha : a ∈ Ioc (0:ℝ) r) (hf : G.f S 0 x a = 0) : a = m := by
  rw [f_zero] at hf
  exact h.mono.injOn (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hm)
    (((mul_eq_zero.mp hf).resolve_left ha.1.ne').trans he.symm)

end Positive

theorem root_unique (h : G.Root S x a) (h' : G.Root S x b) : a = b := by
  rcases lt_trichotomy a b with ha|he|hb
  · exact False.elim ((h'.2.2 _ ⟨h.1,ha⟩).ne h.2.1)
  · exact he
  exact False.elim ((h.2.2 _ ⟨h'.1,hb⟩).ne h'.2.1)

theorem branch_eq (hx : S.D.P.b < x) (h : G.Root S x m) : G.branch S x = m := by
  rw [branch,ite_eq_left hx]
  exact root_unique (Classical.epsilon_spec (show ∃ m, G.Root S x m from ⟨m,h⟩)) h


theorem branch_profile (hs : S.Stage) (hn : Even S.D.n) (hg : G.Germ S)
    (hp : ∀ᶠ x in 𝓝 S.D.P.b, G.Positive S r x) :
    (∃ U, Power.Profile S.D.P.b S.power (G.branch S) U) ∧
    ∀ᶠ x in 𝓝[>] S.D.P.b, G.Root S x (G.branch S x) ∧ G.branch S x < r := by
  obtain ⟨g,hh⟩ := rate_factor hs hn
  obtain ⟨U,hu,ha,he⟩ := hh.solve hs hg hp.self_of_nhds.pos
  let f := Power.scaled S.D.P.b S.power U
  have hu' := hu.of_le (m := 1) (by norm_num)
  have hU : Power.Profile S.D.P.b S.power f U := ⟨hs.power_pos,hu',ha,.rfl⟩
  have ht := (Power.tendsto S.D.P.b hs.power_pos).mono_left
    (nhdsWithin_le_nhds (s := Ioi S.D.P.b))
  have hb : ∀ᶠ x in 𝓝[>] S.D.P.b, G.Root S x (f x) ∧ f x < r := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,ht.eventually he,
      (hu.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds ha),
      hh.eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      hU.limit.eventually (gt_mem_nhds hp.self_of_nhds.radius)] with x hx hv h₁ hl hx' hr
    have hd : 0 < x-S.D.P.b := sub_pos.mpr hx'
    have hf : 0 < f x := mul_pos (Real.rpow_pos_of_pos hd _) h₁
    refine ⟨hx.root ⟨hf,hr.le⟩ ?_,hr⟩
    simp only [RateFactor.normalized,Power.arguments] at hv
    rw [growth,hl]
    unfold f Power.scaled Power.arguments
    rw [mul_pow,hs.power_mul hd.le,mul_assoc,sub_eq_zero.mp hv,neg_add_cancel]
  have hf : G.branch S =ᶠ[𝓝[>] S.D.P.b] f := by
    filter_upwards [hb,self_mem_nhdsWithin] with x hx hx'
    exact branch_eq hx' hx.1
  exact ⟨⟨U,hs.power_pos,hu',ha,hf⟩,(hf.and hb).mono fun x hx => by rw [hx.1]; exact hx.2⟩

end Graph
end ReturnLaws

