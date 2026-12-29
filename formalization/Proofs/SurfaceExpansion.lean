module

public import Statement
public import Proofs.SurfacePull

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## From an extended difference quotient to the frozen second-order estimate -/

set_option synthInstance.maxHeartbeats 180000
namespace Surface
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x m e a b r ρ C K : ℝ} {i j k : ℕ}
variable {p : ℝ → ℝ → E} {g : ℝ → E} {U : Plane × E → F} {z : Plane}
    {Y : Surface F} {Q : ℝ → Plane → F} {L : Plane → F}

def slice (Y : Surface F) (e : ℝ) (z : Plane) := Y e z.1 z.2

def lead (Y : Surface F) (z : Plane) := first Y z.1 z.2

def remainder (Y : Surface F) (e : ℝ) (z : Plane) :=
  slice Y e z - slice Y 0 z - e • lead Y z

def Good (Y : Surface F) (j : ℕ) (C : ℝ) (w : ℝ × Plane) :=
  Tendsto (fun e => e⁻¹ • (slice Y e w.2 - slice Y 0 w.2)) (𝓝[>] 0) (𝓝 (lead Y w.2)) ∧
  ContDiffAt ℝ j (lead Y) w.2 ∧ ContDiffAt ℝ j (slice Y w.1) w.2 ∧
    ∀ i ≤ j, ‖iteratedFDeriv ℝ i (remainder Y w.1) w.2‖ ≤ C*w.1^2

def Expanded (Y : Surface F) (j : ℕ) (z : Plane) :=
  ∃ C > 0, ∀ᶠ w in slab z, Good Y j C w

theorem Good.mono (h : Good Y j C (e,z)) (hC : C ≤ K) (hij : i ≤ j) :
    Good Y i K (e,z) :=
  ⟨h.1,h.2.1.of_le (by exact_mod_cast hij),h.2.2.1.of_le (by exact_mod_cast hij),
    fun k hk => (h.2.2.2 k (hk.trans hij)).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg e))⟩

theorem Good.zero (h : ContDiffAt ℝ j (slice Y 0) z)
    (hl : ContDiffAt ℝ j (lead Y) z)
    (ht : Tendsto (fun e => e⁻¹ • (slice Y e z - slice Y 0 z)) (𝓝[>] 0) (𝓝 (lead Y z))) :
    Good Y j C (0,z) := by
  refine ⟨ht,hl,h,?_⟩
  intro i hi
  have he : remainder Y 0 = fun _ => 0 := by funext w; simp [remainder]
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero]
  simp

theorem across {P : ℝ × Plane → Prop} (h : ∀ᶠ w in wedge z, P w) :
    ∀ᶠ y in 𝓝 z, Small fun e => P (e,y) := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  exact (eventually_mem_set.mpr hv).mono fun _ hy =>
    (eventually_mem_set.mpr hu).mono fun _ he => h ⟨he,hy⟩

theorem quotient_limit (he : ∀ᶠ w in wedge z,
      slice Y w.1 w.2 - slice Y 0 w.2 = w.1 • Q w.1 w.2)
    (hb : ∀ᶠ w in wedge z, ‖Q w.1 w.2 - L w.2‖ ≤ C*w.1) :
    ∀ᶠ y in 𝓝 z, Tendsto (fun e => e⁻¹ • (slice Y e y - slice Y 0 y))
      (𝓝[>] 0) (𝓝 (L y)) := by
  filter_upwards [across (he.and (hb.and (wedge_pos z)))] with y hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun e => C*e)
  · filter_upwards [hy] with e h
    rw [h.1,inv_smul_smul₀ h.2.2.ne']
    exact h.2.1
  · simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))


theorem of_quotient (h₀ : ContDiffAt ℝ j (slice Y 0) z)
    (hl : ContDiffAt ℝ j L z) (hq : ∀ᶠ w in wedge z, ContDiffAt ℝ j (Q w.1) w.2)
    (he : ∀ᶠ w in wedge z, slice Y w.1 w.2 - slice Y 0 w.2 = w.1 • Q w.1 w.2)
    (hC : 0 < C) (hb : ∀ᶠ w in wedge z, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (Q w.1 - L) w.2‖ ≤ C*w.1) :
    Expanded Y j z := by
  have ht := quotient_limit (L := L) (C := C) he (hb.mono fun w hw => by
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using hw 0 (Nat.zero_le _))
  have ha : lead Y =ᶠ[𝓝 z] L := ht.mono fun _ hw => hw.limUnder_eq
  have hd : ∀ᶠ y in 𝓝 z, Good Y j C (0,y) := by
    filter_upwards [ht,ha.eventuallyEq_nhds,h₀.eventually (by simp),
      hl.eventually (by simp)] with y hy he' hz hl'
    exact Good.zero hz (hl'.congr_of_eventuallyEq he') (by rw [he'.eq_of_nhds]; exact hy)
  refine ⟨C,hC,slab_iff.mpr ⟨?_,hd⟩⟩
  have hh := wedge_local (P := fun e y => slice Y e y - slice Y 0 y = e • Q e y) he
  filter_upwards [hq,hh,hb,wedge_pos z,hd.prod_inr (𝓝[>] (0:ℝ)),
    ha.eventuallyEq_nhds.prod_inr (𝓝[>] (0:ℝ)),
    (hl.eventually (by simp)).prod_inr (𝓝[>] (0:ℝ))] with ⟨e,y⟩ hq' he' hb' hp hg hh' hl'
  refine ⟨hg.1,hg.2.1,?_,?_⟩
  · exact ((hq'.const_smul e).add hg.2.2.1).congr_of_eventuallyEq
      (he'.mono fun x hx => sub_eq_iff_eq_add.mp hx)
  have hw : remainder Y e =ᶠ[𝓝 y] e • (Q e - L) := by
    filter_upwards [he',hh'] with v hu hv
    simp only [remainder,hu,hv,Pi.smul_apply,Pi.sub_apply,smul_sub]
  intro i hi
  rw [(hw.iteratedFDeriv ℝ i).self_of_nhds,iteratedFDeriv_const_smul_apply (i := i) (a := e) (f := Q e - L) (x := y)
    ((hq'.sub hl').of_le (by exact_mod_cast hi)),norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hb' i hi) hp.le).trans_eq (by dsimp only; ring)


variable [CompleteSpace F]

/-- A chart in independent inputs. The input family need not be smooth in ε. -/
theorem of_model {W : (Plane × E) × ℝ → F}
    (h : JetClose j p g z.1) (hw : ContDiffAt ℝ (j+2:ℕ) W (atPoint g z,0))
    (he : ∀ᶠ w in wedge z, slice Y w.1 w.2 = W (atPoint (p w.1) w.2,w.1))
    (hz : ∀ᶠ q in 𝓝 (atPoint g z), W (q,0) = slice Y 0 q.1) :
    Expanded Y j z := by
  let V : Plane × ℝ × E → F := fun q => factor W ((q.1,q.2.2),q.2.1)
  have hp := (JetClose.parameter j z.1).pair h
  have hl : ContDiffAt ℝ (j+1:ℕ) (fun q : Plane × ℝ × E => ((q.1,q.2.2),q.2.1))
      (z,(0:ℝ),g z.1) := by fun_prop
  have hv : ContDiffAt ℝ (j+1:ℕ) V (atPoint (fun x => ((0:ℝ),g x)) z) := by
    exact ContDiffAt.comp (g := factor W) (f := fun q : Plane × ℝ × E =>
      ((q.1,q.2.2),q.2.1)) _ (factor_smooth (j := j+1) hw) hl
  have ht : ContDiffAt ℝ j V (atPoint (fun x => ((0:ℝ),g x)) z) := hv.of_le (by simp)
  have ha : ContDiffAt ℝ j (atPoint g) z :=
    contDiffAt_id.prodMk (h.model.comp z contDiffAt_fst)
  have h₀ : ContDiffAt ℝ j (slice Y 0) z :=
    ((hw.of_le (m := j) (by simp)).comp z
      (f := fun y => (atPoint g y,0)) (ha.prodMk contDiffAt_const)).congr_of_eventuallyEq
        ((ha.continuousAt.eventually hz).mono fun _ h' => h'.symm)
  obtain ⟨C,hC,hb⟩ := pull_bounds (U := V) (z := z) hp hv
  refine of_quotient (Y := Y) (z := z) (Q := fun e => pull V (fun x => (e,p e x)))
    (L := pull V (fun x => (0,g x))) h₀ (pull_model (U := V) (z := z) hp.model ht)
      (pull_near (U := V) (z := z) hp ht) ?_ hC hb
  have hu : Tendsto (fun w : ℝ × Plane => (atPoint (p w.1) w.2,w.1)) (wedge z)
      (𝓝 (atPoint g z,0)) :=
    (at_limit (z := z) h).prodMk_nhds (tendsto_fst.mono_right nhdsWithin_le_nhds)
  filter_upwards [he,(at_limit (z := z) h).eventually hz,
    hu.eventually (factor_near (hw.of_le (by exact_mod_cast (by omega : 1 ≤ j+2))))] with w he' hz' hd
  exact (congrArg₂ (· - ·) he' hz'.symm).trans hd.symm

end Surface
end ReturnLaws

