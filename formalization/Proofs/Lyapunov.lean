module

public import Statement
public import Proofs.Hurwitz
public import Proofs.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Positive Lyapunov metric by continuation inside the stable cone -/

set_option synthInstance.maxHeartbeats 160000
variable {n : ℕ} {A B H : Op n} {z : ℂ} {s t r l : ℝ}

namespace Lyapunov
open Metric
variable {x : Vec n}

def energy (H : Op n) (x : Vec n) := ⟪x,H x⟫
def Nonnegative (H : Op n) := ∀ x, 0 ≤ energy H x

theorem energy_smul (H : Op n) (r : ℝ) (x : Vec n) :
    energy H (r • x) = r^2*energy H x := by
  rw [energy,energy,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,sq]

theorem energy_unit {K : ℝ}
    (h : ∀ x ∈ sphere (0:Vec n) 1, K ≤ energy H x) (x : Vec n) :
    K * ‖x‖^2 ≤ energy H x := by
  by_cases hx : x = 0
  · simp [hx,energy]
  have hh := mul_le_mul_of_nonneg_right (h (NormedSpace.normalize x)
    (by rw [mem_sphere,dist_zero_right,NormedSpace.norm_normalize hx])) (sq_nonneg ‖x‖)
  rwa [mul_comm (energy _ _),← energy_smul,NormedSpace.norm_smul_normalize] at hh

theorem strict (h : Below A 0) (hh : Nonnegative (form A)) (hx : x ≠ 0) :
    0 < energy (form A) x := by
  by_contra! hn
  let f := fun t : ℝ => x + t • A x
  have hf : f 0 = x := by simp [f]
  have hd : HasDerivAt f (A x) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (A x)).const_add x)
  have hm : IsLocalMin (fun t => energy (form A) (f t)) 0 := by
    exact Eventually.of_forall fun t => (hf.symm ▸ hn : energy (form A) (f 0) ≤ 0).trans (hh _)
  have hg := hd.inner ℝ ((form A).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hz := hm.hasDerivAt_eq_zero hg
  rw [Function.comp_apply,hf,add_comm,balance h] at hz
  exact (neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))) hz

theorem open_positive (h : Below A 0) (hh : Nonnegative (form A)) :
    ∀ᶠ B in 𝓝 A, Nonnegative (form B) := by
  have hu : ∀ᶠ B in 𝓝 A, ∀ x ∈ sphere (0:Vec n) 1, 0 ≤ energy (form B) x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    have hx : y ≠ 0 := by rintro rfl; simp at hy
    have hh' : ContinuousAt (fun p : Op n × Vec n => form p.1) (A,y) :=
      (smooth h).continuousAt.comp (x := (A,y)) (f := Prod.fst) (g := form) continuousAt_fst
    have hc : ContinuousAt (fun p : Op n × Vec n => energy (form p.1) p.2) (A,y) :=
      continuousAt_snd.inner (hh'.clm_apply continuousAt_snd)
    exact (hc.eventually (lt_mem_nhds (strict h hh hx))).mono fun _ ht => ht.le
  filter_upwards [hu] with B hb x
  simpa only [zero_mul] using energy_unit hb x

theorem fixed_sign (h : Below A 0) :
    ∀ᶠ B in 𝓝 A, Nonnegative (form A) ↔ Nonnegative (form B) := by
  by_cases hh : Nonnegative (form A)
  · exact (open_positive h hh).mono fun _ hb => iff_of_true hh hb
  have hn : ∃ x, energy (form A) x < 0 := by simpa [Nonnegative] using hh
  obtain ⟨x,hx⟩ := hn
  have hc : ContinuousAt (fun B => energy (form B) x) A :=
    continuousAt_const.inner ((smooth h).continuousAt.clm_apply continuousAt_const)
  exact (hc.eventually (gt_mem_nhds hx)).mono fun _ ht =>
    iff_of_false hh (fun h' => ht.not_ge (h' x))


theorem nonnegative (h : Below A 0) : Nonnegative (form A) := by
  let F := fun t : ℝ => t • A - (1-t) • (1:Op n)
  let P := fun t => Nonnegative (form (F t))
  have hc : Continuous F := (continuous_id.smul continuous_const).sub
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hl (t) (ht : t ∈ Icc (0:ℝ) 1) : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, P t ↔ P s :=
    (hc.continuousAt.eventually (fixed_sign (show Below (F t) 0 from h.homotopy ht))).filter_mono
      nhdsWithin_le_nhds
  have hh : P 0 ↔ P 1 := isPreconnected_Icc.induction₂ (fun s t => P s ↔ P t) hl
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h₀ : F 0 = -1 := by unfold F; ext x i; simp
  have h₁ : F 1 = A := by unfold F; ext x i; simp
  unfold P at hh
  rw [h₁] at hh
  apply hh.mp
  intro x
  have hb := balance (h.homotopy (left_mem_Icc.mpr zero_le_one)) x
  change ⟪F 0 x,form (F 0) x⟫ + ⟪x,form (F 0) (F 0 x)⟫ = _ at hb
  rw [show F 0 x = -x by rw [h₀]; rfl,map_neg,inner_neg_left,inner_neg_right] at hb
  unfold energy
  linarith only [hb,sq_nonneg ‖x‖]

theorem positive (h : Below A 0) (hx : x ≠ 0) : 0 < energy (form A) x :=
  strict h (nonnegative h) hx

theorem energy_le (H : Op n) (x : Vec n) : energy H x ≤ ‖H‖ * ‖x‖^2 :=
  (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (H.le_opNorm x)
    (norm_nonneg _)).trans_eq (by ring))

theorem compact_lower {E : Type} [TopologicalSpace E] {S : Set E} {B : E → Op n}
    (hs : IsCompact S) (hb : ContinuousOn B S) (hh : ∀ t ∈ S, Below (B t) 0) :
    ∃ c > 0, ∀ t ∈ S, ∀ x, c*‖x‖^2 ≤ energy (form (B t)) x := by
  let V := S ×ˢ sphere (0:Vec n) 1
  have hc : ContinuousOn (fun t => form (B t)) S :=
    fun t ht => ((smooth (hh t ht)).continuousAt.comp_continuousWithinAt (hb t ht))
  have hv : IsCompact V := hs.prod (isCompact_sphere _ _)
  have hp (p) (hv : p ∈ V) : 0 < energy (form (B p.1)) p.2 := by
    apply positive (hh p.1 hv.1)
    exact norm_ne_zero_iff.mp ((show ‖p.2‖ = 1 by
      simpa only [mem_sphere,dist_zero_right] using hv.2).trans_ne one_ne_zero)
  have hd : ContinuousOn (fun p => energy (form (B p.1)) p.2) V := by
    have he : ContinuousOn (fun p => form (B p.1)) V :=
      hc.comp continuousOn_fst (fun _ ht => ht.1)
    exact continuousOn_snd.inner (he.clm_apply continuousOn_snd)
  by_cases hn : V.Nonempty
  · obtain ⟨p,hv,hm⟩ := hv.exists_isMinOn hn hd
    refine ⟨_,hp p hv,?_⟩
    intro t ht
    apply energy_unit
    intro x hx
    have h := hm (show (t,x) ∈ V from ⟨ht,hx⟩)
    exact h
  refine ⟨1,one_pos,?_⟩
  intro t ht
  apply energy_unit
  intro x hx
  exact (hn ⟨(t,x),ht,hx⟩).elim

end Lyapunov
end ReturnLaws
