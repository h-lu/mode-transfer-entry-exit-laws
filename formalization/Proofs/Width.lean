module

public import Statement
public import Proofs.OrderedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrated-deficit widths

All subdivisions here are made by mass. No bound on the number of meetings
or on the number of components of a sublevel set is used. -/

variable {g : ℝ → ℝ} {a b e s t u v x w : ℝ}

theorem prim_cont (cg : ContinuousOn g (Icc a b)) (hs : s ∈ Icc a b) :
    ContinuousOn (fun t => ∫ x in s..t, g x) (Icc a b) :=
  fun _ ht => (Volterra.primitive cg hs ht).continuousWithinAt

theorem prim_rev_cont (cg : ContinuousOn g (Icc a b)) (ht : t ∈ Icc a b) :
    ContinuousOn (fun s => ∫ x in s..t, g x) (Icc a b) :=
  (prim_cont cg ht).neg.congr (fun _ _ => intervalIntegral.integral_symm _ _)

theorem integral_cut (cg : ContinuousOn g (Icc a b))
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in s..x, g r) + (∫ r in x..t, g r) = ∫ r in s..t, g r :=
  intervalIntegral.integral_add_adjacent_intervals (cII cg hs hx) (cII cg hx ht)

theorem integral_subinterval (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (ha : a ≤ u) (hu : u ≤ s) (hst : s ≤ t) (hv : t ≤ v) (hb : v ≤ b) :
    (∫ r in s..t, g r) ≤ ∫ r in u..v, g r := by
  have huv := hu.trans (hst.trans hv)
  exact intervalIntegral.integral_mono_interval hu hst hv
    (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun z hz => hg z ⟨ha.trans hz.1.le,hz.2.trans hb⟩))
    (cII cg ⟨ha,huv.trans hb⟩ ⟨ha.trans huv,hb⟩)

theorem cut_mass (cg : ContinuousOn g (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hw : 0 ≤ w) (hm : w ≤ ∫ x in s..t, g x) :
    ∃ x ∈ Icc s t, (∫ r in s..x, g r) = w := by
  exact intermediate_value_Icc ht.1 ((prim_cont cg hs).mono (Icc_subset_Icc hs.1 ht.2))
    (show w ∈ Icc (∫ r in s..s, g r) (∫ r in s..t, g r) from ⟨by simpa,hm⟩)

theorem width_le (hab : a ≤ b) (he : 0 ≤ e)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, (∫ x in s..t, g x) ≤ e → t-s ≤ w) :
    width a b e g ≤ w := by
  unfold width
  refine csSup_le ⟨0,a,left_mem_Icc.mpr hab,a,left_mem_Icc.mpr hab,
    (sub_self _).symm,by simpa⟩ ?_
  rintro _ ⟨s,hs,t,ht,rfl,hc⟩
  exact h s hs t ht hc

theorem le_width (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hm : (∫ x in s..t, g x) ≤ e) : t-s ≤ width a b e g := by
  refine le_csSup ?_ ⟨s,hs,t,ht,rfl,hm⟩
  refine ⟨b-a, ?_⟩
  rintro _ ⟨u,hu,v,hv,rfl,_⟩
  exact sub_le_sub hv.2 hu.1

theorem width_len (hab : a ≤ b) (he : 0 ≤ e) (g : ℝ → ℝ) :
    width a b e g ≤ b-a :=
  width_le hab he (fun _ hs _ ht _ => sub_le_sub ht.2 hs.1)

theorem width_nonneg (hab : a ≤ b) (he : 0 ≤ e) (g : ℝ → ℝ) : 0 ≤ width a b e g := by
  simpa only [sub_self] using le_width (g := g) (e := e) (left_mem_Icc.mpr hab)
    (left_mem_Icc.mpr hab) (by simpa)


theorem width_attained (hab : a ≤ b) (he : 0 ≤ e) (cg : ContinuousOn g (Icc a b)) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc s b, width a b e g = t-s ∧ (∫ x in s..t, g x) ≤ e := by
  let S := Icc a b
  let F := fun y => ∫ x in a..y, g x
  let T := {p : S × S | p.1.val ≤ p.2.val} ∩
    {p : S × S | F p.2 - F p.1 ≤ e}
  have ca : Continuous (fun u : S => F u) :=
    continuousOn_iff_continuous_domRestrict.mp (prim_cont cg (left_mem_Icc.mpr hab))
  have ci : IsCompact T := by
    apply IsClosed.isCompact
    exact (isClosed_le (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le ((ca.comp continuous_snd).sub (ca.comp continuous_fst)) continuous_const)
  let p0 : S := ⟨a,left_mem_Icc.mpr hab⟩
  have nt : T.Nonempty := ⟨(p0,p0),le_refl p0.val,show F p0 - F p0 ≤ e by simpa⟩
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,maxi⟩ := ci.exists_isMaxOn nt
    ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst)).continuousOn
  have eq (s t : S) : (∫ x in s.val..t.val, g x) = F t - F s :=
    eq_sub_of_add_eq' (integral_cut cg (left_mem_Icc.mpr hab) s.property t.property)
  have hc : (∫ x in u.val..v.val, g x) ≤ e := (eq u v).trans_le hv
  refine ⟨u,u.property,v,⟨hu,v.property.2⟩,le_antisymm (width_le hab he ?_)
    (le_width u.property ⟨hu,v.property.2⟩ hc),hc⟩
  intro s hs t ht hm
  let t' : S := ⟨t,hs.1.trans ht.1,ht.2⟩
  exact maxi (a := (⟨s,hs⟩,t')) ⟨ht.1,(eq ⟨s,hs⟩ t').symm.trans_le hm⟩

theorem width_subdivide (cg : ContinuousOn g (Icc a b)) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (m : ℕ) (hm : (∫ x in s..t, g x) < ((m:ℝ)+1)*e) :
    t-s ≤ ((m:ℝ)+1) * width a b e g := by
  have hw := width_nonneg (hs.1.trans hs.2) he.le g
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hm ⊢
    exact le_width hs ht hm.le
  | succ m ih =>
    push_cast at hm ⊢
    rw [add_mul,one_mul]
    rcases le_total (∫ x in s..t, g x) e with hl | hl
    · exact (le_width hs ht hl).trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨u,hu,eq⟩ := cut_mass cg hs ht he.le hl
    have u' : u ∈ Icc a b := ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
    have hsub := integral_cut cg hs u' ⟨hs.1.trans ht.1,ht.2⟩
    have hc := ih u' ⟨hu.2,ht.2⟩ (by linarith)
    linarith [le_width hs ⟨hu.1,u'.2⟩ eq.le]

theorem width_deficit (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    t-s ≤ ((∫ x in s..t, g x) / e + 1) * width a b e g := by
  let r := (∫ x in s..t, g x)/e
  have hr : 0 ≤ r := div_nonneg (intervalIntegral.integral_nonneg ht.1
    (fun x hx => hg x (Icc_subset_Icc hs.1 ht.2 hx))) he.le
  exact (width_subdivide cg he hs ht ⌊r⌋₊
    ((div_lt_iff₀ he).mp (Nat.lt_floor_add_one r))).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le hr) 1)
      (width_nonneg (hs.1.trans hs.2) he.le g))

theorem width_pos (hab : a < b) (he : 0 < e) (cg : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) : 0 < width a b e g := by
  apply lt_of_le_of_ne (width_nonneg hab.le he.le g)
  intro hz
  have h := width_deficit cg hg he (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  rw [← hz,mul_zero] at h
  exact (sub_pos.mpr hab).not_ge h

end ReturnLaws
