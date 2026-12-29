module

public import Statement
public import Proofs.Hurwitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quantitative continuity of the spectral abscissa without spectral separation -/

set_option synthInstance.maxHeartbeats 160000
open Polynomial Metric
open scoped Matrix.Norms.Operator
variable {n : ℕ} {A B : Op n} {z : ℂ} {L C : ℝ}

theorem cp_card (A : Op n) : (cp A).roots.card = n := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,cp,Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

theorem cp_root (A : Op n) (z : ℂ) : z ∈ (cp A).roots ↔ (cp A).eval z = 0 :=
  mem_roots (Matrix.charpoly_monic _).ne_zero

theorem greatest_absc (A : Op n) (hn : 0 < n) :
    IsGreatest {s | ∃ z : ℂ, (cp A).eval z = 0 ∧ z.re = s} (absc A) := by
  let S := {s | ∃ z : ℂ, (cp A).eval z = 0 ∧ z.re = s}
  have he : S = Complex.re '' {z | z ∈ (cp A).roots} := by
    ext s
    simp only [S,mem_ofPred_eq,mem_image,cp_root]
  have hf : S.Finite := by
    rw [he]
    exact (cp A).roots.finite_toSet.image _
  have hne : S.Nonempty := by
    rw [he]
    obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rwa [cp_card] : 0 < (cp A).roots.card)
    exact ⟨z.re,z,hz,rfl⟩
  obtain ⟨x,hx⟩ := hf.isCompact.exists_isGreatest hne
  change IsGreatest S (sSup S)
  rwa [hx.csSup_eq]

theorem re_le_absc (hz : (cp A).eval z = 0) : z.re ≤ absc A := by
  have hn : 0 < n := (cp_card A) ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨z,(cp_root _ _).mpr hz⟩
  exact (greatest_absc A hn).2 ⟨z,hz,rfl⟩

theorem absc_attained (hn : 0 < n) (A : Op n) :
    ∃ z : ℂ, (cp A).eval z = 0 ∧ z.re = absc A := (greatest_absc A hn).1

theorem cp_lower (A : Op n) (hz : absc A ≤ z.re) :
    (z.re-absc A)^n ≤ ‖(cp A).eval z‖ := by
  rw [(IsAlgClosed.splits (cp A)).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _) z]
  have hn : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod :=
    fun s => map_multiset_prod (normHom : ℂ →*₀ ℝ) s
  rw [hn,Multiset.map_map]
  have hh := Multiset.prod_map_le_prod_map₀ (s := (cp A).roots)
    (fun _ => z.re-absc A) (fun w => ‖z-w‖) (fun _ _ => sub_nonneg.mpr hz)
    (fun w hw => (sub_le_sub_left (re_le_absc ((cp_root _ _).mp hw)) z.re).trans
      (Complex.re_le_norm (z-w)))
  rw [Multiset.map_const',Multiset.prod_replicate,cp_card] at hh
  exact hh

theorem root_bound (L : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ A : Op n, ‖A‖ ≤ L → ∀ z : ℂ, (cp A).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Op n) L).exists_bound_of_continuousOn
    complexMat_cont.continuousOn
  refine ⟨max 1 (M*‖(1:Matrix (Fin n) (Fin n) ℂ)‖),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro A hA z hz
  apply le_trans _ (le_max_right _ _)
  apply (spectrum.norm_le_norm_mul_of_mem ((spectrum_iff _ _).mpr hz)).trans
  exact mul_le_mul_of_nonneg_right (hM _ (by simpa using hA)) (norm_nonneg _)

theorem smooth_prod {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → E → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg _).mul ih

theorem cp_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Op n × ℂ => (cp z.1).eval z.2) := by
  simp only [cp,Matrix.eval_charpoly,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply smooth_prod
  intro i
  rw [show (fun z : Op n × ℂ => (Matrix.scalar (Fin n) z.2 -
      (mat z.1).map (algebraMap ℝ ℂ)) (σ i) i) =
    fun z => (if σ i = i then z.2 else 0) - (mat z.1 (σ i) i : ℂ) by
      ext z; simp [Matrix.scalar_apply,Matrix.diagonal_apply]]
  apply ContDiff.sub
  · split_ifs <;> fun_prop
  simp only [mat_entry]
  exact Complex.ofRealCLM.contDiff.comp ((coordinate (σ i)).contDiff.comp
    (contDiff_fst.clm_apply (contDiff_const (c := axis i))))

theorem cp_lip (n : ℕ) (L R : ℝ) : ∃ C > 0, ∀ A B : Op n, ‖A‖ ≤ L → ‖B‖ ≤ L →
    ∀ z : ℂ, ‖z‖ ≤ R → ‖(cp A).eval z - (cp B).eval z‖ ≤ C*‖A-B‖ := by
  obtain ⟨M,hM⟩ := (cp_smooth n).contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_closedBall (0:Op n) L).prod (convex_closedBall (0:ℂ) R))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨M+1,by positivity,?_⟩
  intro A B hA hB z hz
  have hz' : z ∈ closedBall (0:ℂ) R := by simpa using hz
  have hh := hM.dist_le_mul (x := (A,z)) (y := (B,z))
    ⟨by simpa using hA,hz'⟩ ⟨by simpa using hB,hz'⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem absc_variation (hn : 0 < n) (L : ℝ) : ∃ C > 0, ∀ A B : Op n,
    ‖A‖ ≤ L → ‖B‖ ≤ L → |absc A-absc B|^n ≤ C*‖A-B‖ := by
  obtain ⟨R,_,hR⟩ := root_bound L n
  obtain ⟨C,hC,hk⟩ := cp_lip n L R
  have hh (A B : Op n) (ha : ‖A‖ ≤ L) (hb : ‖B‖ ≤ L) (he : absc B ≤ absc A) :
      (absc A-absc B)^n ≤ C*‖A-B‖ := by
    obtain ⟨z,hz,hz'⟩ := absc_attained hn A
    have h := hk _ _ ha hb z (hR _ ha _ hz)
    rw [hz,zero_sub,norm_neg] at h
    rw [← hz'] at he ⊢
    exact (cp_lower _ he).trans h
  refine ⟨C,hC,fun A B ha hb => ?_⟩
  rcases le_total (absc B) (absc A) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh _ _ ha hb h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),norm_sub_rev]
  exact hh _ _ hb ha h

theorem absc_continuous (hn : 0 < n) : Continuous (absc (n := n)) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  obtain ⟨C,hC,hb⟩ := absc_variation hn (‖A‖+1)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε^n/C),by positivity,?_⟩
  intro B hB
  have hb' := hB.trans_le (min_le_left _ _)
  have ht := (norm_le_norm_add_norm_sub' B A).trans
    (add_le_add le_rfl (show ‖B-A‖ ≤ 1 by rw [← dist_eq_norm]; exact hb'.le))
  have hu := hb B A ht (le_add_of_nonneg_right zero_le_one)
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ n hε.le
  apply hu.trans_lt
  rw [mul_comm,← lt_div_iff₀ hC,← dist_eq_norm]
  exact hB.trans_le (min_le_right _ _)

theorem absc_shift (hn : 0 < n) (A : Op n) (t : ℝ) :
    absc (A - t • 1) = absc A - t := by
  obtain ⟨z,hz,hv⟩ := absc_attained hn A
  obtain ⟨w,hw,hu⟩ := absc_attained hn (A - t • 1)
  have hh := re_le_absc ((spectral_shift A t w).mp hw)
  have hi := re_le_absc ((spectral_shift A t (z-t)).mpr (by rwa [sub_add_cancel]))
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at hh hi
  linarith

theorem absc_scale (hn : 0 < n) (A : Op n) (ht : 0 < L) :
    absc (L • A) = L * absc A := by
  obtain ⟨z,hz,hv⟩ := absc_attained hn A
  obtain ⟨w,hw,hu⟩ := absc_attained hn (L • A)
  have hh := re_le_absc ((spectral_smul A ht.ne' w).mp hw)
  have hi := re_le_absc ((spectral_smul A ht.ne' (L*z)).mpr
    (by rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]))
  rw [Complex.div_ofReal_re,hu,div_le_iff₀ ht,mul_comm] at hh
  rw [Complex.re_ofReal_mul,hv] at hi
  exact le_antisymm hh hi

end ReturnLaws
