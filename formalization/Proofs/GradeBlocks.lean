module

public import Statement
public import Proofs.GradeErrors

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Evaluation in complementary coordinates, including a zero-dimensional complement -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

abbrev fstC (g n : ℕ) := extractAt g n 0
abbrev sndC (g n : ℕ) := extractAt (n-g) n g

def fuse (n g : ℕ) (y : Vec g) (v : Vec (n-g)) : Vec n :=
  insertAt n g 0 y + insertAt n (n-g) g v

theorem fst_insert (hg : g ≤ n) (y : Vec g) : fstC g n (insertAt n g 0 y) = y :=
  extract_insert (by omega) _

theorem snd_insert (hg : g ≤ n) (v : Vec (n-g)) :
    sndC g n (insertAt n (n-g) g v) = v := extract_insert (by omega) _

theorem fst_lower (hg : g ≤ n) (v : Vec (n-g)) : fstC g n (insertAt n (n-g) g v) = 0 := by
  ext i
  have hi : i.val+0 = (⟨i.val,by omega⟩ : Fin n).val := rfl
  rw [fstC,extract_inside _ hi,insert_outside _ (by omega)]
  rfl

theorem snd_upper (hg : g ≤ n) (y : Vec g) : sndC g n (insertAt n g 0 y) = 0 := by
  ext i
  have hi : i.val+g = (⟨i.val+g,by omega⟩ : Fin n).val := rfl
  rw [sndC,extract_inside _ hi,insert_outside _ (by omega)]
  rfl

theorem fst_fuse (hg : g ≤ n) (y : Vec g) (v : Vec (n-g)) :
    fstC g n (fuse n g y v) = y := by rw [fuse,map_add,fst_insert hg,fst_lower hg,add_zero]

theorem snd_fuse (hg : g ≤ n) (y : Vec g) (v : Vec (n-g)) :
    sndC g n (fuse n g y v) = v := by rw [fuse,map_add,snd_insert hg,snd_upper hg,zero_add]

theorem fuse_split (g : ℕ) (z : Vec n) : fuse n g (fstC g n z) (sndC g n z) = z := by
  change headProj n g z + ((insertAt n (n-g) g).comp (extractAt (n-g) n g)) z = _
  rw [← complement,sub_apply,one_apply_eq_self,add_sub_cancel]

theorem vec_eq {z w : Vec n} (ht : fstC g n z = fstC g n w) (hl : sndC g n z = sndC g n w) :
    z = w := by
  calc
    z = _ := (fuse_split g z).symm
    _ = w := by rw [ht,hl,fuse_split]

theorem blocked {A : Op n} (h : blockPart g A = A) (z : Vec n) :
    A z = fuse n g (groupBlock g A (fstC g n z)) (lowerBlock g A (sndC g n z)) := by
  calc
    A z = blockPart g A z := by rw [h]
    _ = _ := by rw [blockPart,complement]; rfl

theorem fst_block {A : Op n} (hg : g ≤ n) (h : blockPart g A = A) (z : Vec n) :
    fstC g n (A z) = groupBlock g A (fstC g n z) := by
  rw [blocked h z,fst_fuse hg]

theorem snd_block {A : Op n} (hg : g ≤ n) (h : blockPart g A = A) (z : Vec n) :
    sndC g n (A z) = lowerBlock g A (sndC g n z) := by
  rw [blocked h z,snd_fuse hg]

def liftOp (n : ℕ) (D : Op g) : Op n :=
  ((insertAt n g 0).comp D).comp (fstC g n) + (1-headProj n g)

theorem lift_apply (D : Op g) (z : Vec n) :
    liftOp n D z = fuse n g (D (fstC g n z)) (sndC g n z) := by
  rw [liftOp,complement]; rfl

theorem fst_lift (hg : g ≤ n) (D : Op g) (z : Vec n) :
    fstC g n (liftOp n D z) = D (fstC g n z) := by rw [lift_apply,fst_fuse hg]

theorem snd_lift (hg : g ≤ n) (D : Op g) (z : Vec n) :
    sndC g n (liftOp n D z) = sndC g n z := by rw [lift_apply,snd_fuse hg]

theorem lift_mul_one {D E : Op g} (hg : g ≤ n) (h : D*E = 1) :
    liftOp n D * liftOp n E = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [mul_apply_eq_comp,one_apply_eq_self,lift_apply,fst_lift hg,snd_lift hg,← mul_apply_eq_comp,h,
    one_apply_eq_self,fuse_split]

theorem lift_valid {D E : Op g} (hg : g ≤ n) (h : InversePair D E) :
    InversePair (liftOp n D) (liftOp n E) := ⟨lift_mul_one hg h.1,lift_mul_one hg h.2⟩

theorem central_valid (G : Graded n g q) (hg : g ≤ n) (ha : 0 < α) :
    InversePair (G.centralD α) (liftOp n (G.weights α).inverse) :=
  lift_valid hg (G.weights_valid ha)

theorem central_inv (G : Graded n g q) (hg : g ≤ n) (ha : 0 < α) :
    (G.centralD α).inverse = liftOp n (G.weights α).inverse :=
  ContinuousLinearMap.inverse_eq (G.central_valid hg ha).1 (G.central_valid hg ha).2


structure BlockCost (n g : ℕ) (C : ℝ) : Prop where
  large : 1 ≤ C
  fst : ‖fstC g n‖ ≤ C
  snd : ‖sndC g n‖ ≤ C
  sew : ‖insertAt n g 0‖ + ‖insertAt n (n-g) g‖ ≤ C
  array_le : ‖array g‖ ≤ C

theorem block_cost (n g : ℕ) : ∀ᶠ C in atTop, BlockCost n g C := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ‖fstC g n‖,
    eventually_ge_atTop ‖sndC g n‖,eventually_ge_atTop
      (‖insertAt n g 0‖ + ‖insertAt n (n-g) g‖),eventually_ge_atTop ‖array g‖]
    with C hc h₁ h₂ h₃ h₄
  exact ⟨hc,h₁,h₂,h₃,h₄⟩

theorem BlockCost.pos (h : BlockCost n g C) : 0 < C := zero_lt_one.trans_le h.large

def gauge (g : ℕ) (z : Vec n) := max ‖fstC g n z‖ ‖sndC g n z‖

theorem gauge_nonneg (g : ℕ) (z : Vec n) : 0 ≤ gauge g z :=
  le_max_of_le_left (norm_nonneg _)

theorem gauge_smul (g : ℕ) (r : ℝ) (z : Vec n) : gauge g (r • z) = |r| * gauge g z := by
  rw [gauge,map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,gauge,
    mul_max_of_nonneg _ _ (abs_nonneg r)]

theorem BlockCost.gauge_le (h : BlockCost n g C) (z : Vec n) : gauge g z ≤ C*‖z‖ :=
  max_le (((fstC g n).le_opNorm z).trans (mul_le_mul_of_nonneg_right h.fst (norm_nonneg _)))
    (((sndC g n).le_opNorm z).trans (mul_le_mul_of_nonneg_right h.snd (norm_nonneg _)))

theorem BlockCost.fuse_le (h : BlockCost n g C) (y : Vec g) (v : Vec (n-g)) :
    ‖fuse n g y v‖ ≤ C * max ‖y‖ ‖v‖ := by
  refine (norm_add_le _ _).trans ((add_le_add ((insertAt n g 0).le_opNorm y)
    ((insertAt n (n-g) g).le_opNorm v)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.sew (le_max_of_le_left (norm_nonneg _)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

theorem BlockCost.norm_le (h : BlockCost n g C) (z : Vec n) : ‖z‖ ≤ C * gauge g z := by
  simpa only [fuse_split,gauge] using h.fuse_le (fstC g n z) (sndC g n z)

theorem BlockCost.lift_le {D : Op g} (h : BlockCost n g C) (hK : 1 ≤ K) (hd : ‖D‖ ≤ K) :
    ‖liftOp n D‖ ≤ C^2 * K := by
  have hk := zero_lt_one.trans_le hK
  have hc := h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [lift_apply]
  refine (h.fuse_le _ _).trans ?_
  calc
    _ ≤ C * (K * gauge g z) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      refine max_le ((D.le_opNorm _).trans
        (mul_le_mul hd (le_max_left _ _) (norm_nonneg _) hk.le)) ?_
      exact (le_max_right _ _).trans (le_mul_of_one_le_left (gauge_nonneg _ _) hK)
    _ ≤ C * (K * (C * ‖z‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.gauge_le _) hk.le) hc.le
    _ = _ := by ring

end Graded
end ReturnLaws

