module

public import Statement
public import Proofs.EntryStop
public import Proofs.EntryIntegral
public import Proofs.FlowVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Global comparison flow with a moving but stopped parameter -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
open ReturnLaws.Flow
namespace Plant
variable (R : Plant K D γ ρ)

abbrev Settings (q : ℕ) := (Vec q × ℝ) × ℝ
abbrev Driver (q n d : ℕ) := Settings q × ℝ × Phase n d
abbrev Place (q : ℕ) := (Vec q × ℝ) × ℝ × ℝ
abbrev Site (q d : ℕ) := Place q × Vec d

def raw (z : Input q n d) : Phase n d := (z.2.2.2.2 • (R.φ z).2.1, (R.φ z).2.2)

theorem raw_cd : ContDiff ℝ ∞ R.raw :=
  (contDiff_snd.snd.snd.snd.smul R.smooth.snd.fst).prodMk R.smooth.snd.snd

theorem raw_lip : ∃ L, LipschitzWith L R.raw := by
  have hc : HasCompactSupport R.raw := by
    apply HasCompactSupport.of_support_subset_isCompact R.compact
    intro x hx
    refine subset_closure (show x ∈ Function.support R.φ from ?_)
    intro he
    exact hx (by simp [raw,show R.φ x = 0 from he])
  exact ContDiff.lipschitzWith_of_hasCompactSupport hc R.raw_cd (by simp)

def input (z : Site q d) (y : Vec n) : Input q n d :=
  (z.1.1,z.1.2.1,z.2,y,z.1.2.2)

def force (z : Site q d × Vec n) := R.raw (input z.1 z.2)

def pulse (z : Site q d × Vec n) := R.force z - R.force (z.1,0)

theorem force_cd : ContDiff ℝ ∞ R.force :=
  R.raw_cd.comp (f := fun z : Site q d × Vec n => input z.1 z.2) (by unfold input; fun_prop)

theorem pulse_cd : ContDiff ℝ ∞ R.pulse :=
  R.force_cd.sub (R.force_cd.comp (contDiff_fst.prodMk contDiff_const))

theorem pulse_lip : ∃ L, LipschitzWith L R.pulse := by
  obtain ⟨L,hL⟩ := R.raw_lip
  have hl : LipschitzWith 1 (fun z : Site q d × Vec n => input z.1 z.2) := by
    apply LipschitzWith.mk_one
    intro z w
    simp only [input,Prod.dist_eq,max_assoc,max_left_comm,max_comm,le_refl]
  have hf : LipschitzWith (L*1) R.force := hL.comp hl
  exact ⟨_,hf.sub (hf.comp (LipschitzWith.prod_fst.prodMk (LipschitzWith.const 0)))⟩

def place (X : ℝ → ℝ) (p : Settings q) (s : ℝ) : Place q :=
  (p.1,p.1.2 + X s,p.2)

def lookup (X : ℝ → ℝ) (z : Driver q n d) : Site q d × Vec n :=
  ((place X z.1 z.2.1,z.2.2.1),z.2.2.2)

def drive (X : ℝ → ℝ) (z : Driver q n d) : Driver q n d :=
  (0,z.1.2,R.pulse (lookup X z))

theorem drive_cd (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (R.drive X) := by
  refine contDiff_const.prodMk (contDiff_fst.snd.prodMk (R.pulse_cd.comp ?_))
  unfold lookup place
  fun_prop

theorem drive_lip {B : ℝ≥0} (hX : LipschitzWith B X) :
    ∃ M, LipschitzWith M (R.drive X) := by
  obtain ⟨L,hL⟩ := R.pulse_lip
  have hi : LipschitzWith 1 (fun z : Driver q n d => z.1.1) :=
    LipschitzWith.mk_one fun _ _ => (le_max_left _ _).trans (le_max_left _ _)
  have ht : LipschitzWith 1 (fun z : Driver q n d => z.2.1) := by
    apply LipschitzWith.mk_one
    intro z w
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hh := hi.prodMk (((LipschitzWith.prod_snd.comp hi).add (hX.comp ht)).prodMk
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_fst))
  have h₀ : LipschitzWith (1*1) (fun z : Driver q n d => z.2.2) :=
    LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
  have h := (hh.prodMk (LipschitzWith.prod_fst.comp h₀)).prodMk (LipschitzWith.prod_snd.comp h₀)
  exact ⟨_,(LipschitzWith.const 0).prodMk ((LipschitzWith.prod_snd.comp
    LipschitzWith.prod_fst).prodMk (hL.comp h))⟩

/-- A joint smooth solution to the auxiliary extension on all of real time.
The clock argument e*s is allowed to leave compact sets. -/
structure Forward (X : ℝ → ℝ) where
  run : Settings q → Phase n d → ℝ → Phase n d
  cd : ContDiff ℝ ∞ (fun z : Settings q × Phase n d × ℝ => run z.1 z.2.1 z.2.2)
  init : ∀ p v, run p v 0 = v
  ode : ∀ p v s, HasDerivAt (run p v)
    (R.pulse ((place X p (p.2*s),(run p v s).1),(run p v s).2)) s


theorem driven {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℝ × E → E} {rate : P → ℝ} {M : ℝ≥0}
    (hl : LipschitzWith M (fun z : P × ℝ × E => ((0:P),rate z.1,v z)))
    (hc : ContDiff ℝ ∞ (fun z : P × ℝ × E => ((0:P),rate z.1,v z))) :
    ∃ f : P → E → ℝ → E, ContDiff ℝ ∞ (fun z : P × E × ℝ => f z.1 z.2.1 z.2.2) ∧
      (∀ p y, f p y 0 = y) ∧ ∀ p y t, HasDerivAt (f p y) (v (p,rate p*t,f p y t)) t := by
  obtain ⟨Φ,hΦ⟩ := global hl hc
  let Y (p : P) (y : E) s := Φ s (p,0,y)
  have hi (p y) : Y p y 0 = (p,0,y) := hΦ.init _
  have hd (p y t) : HasDerivAt (Y p y) ((0:P),rate (Y p y t).1,v (Y p y t)) t :=
    hΦ.ode t (p,0,y)
  have hp (p y t) : (Y p y t).1 = p := by
    rw [zero_deriv (f := fun u => (Y p y u).1) (fun u => fst_deriv (hd p y u)) t 0,hi]
  have ht (p y s) : (Y p y s).2.1 = rate p*s := by
    have h (t) : HasDerivAt (fun u => (Y p y u).2.1 - rate p*u) 0 t := by
      have hh : HasDerivAt (fun u => (Y p y u).2.1) (rate (Y p y t).1) t :=
        fst_deriv (snd_deriv (hd p y t))
      simpa only [hp,mul_one,sub_self] using hh.fun_sub ((hasDerivAt_id' t).const_mul (rate p))
    have hv := zero_deriv h s 0
    rw [hi] at hv
    simpa [sub_eq_zero] using hv
  have hs : ContDiff ℝ ∞ (fun z : P × E × ℝ => Y z.1 z.2.1 z.2.2) :=
    hΦ.smooth.comp (f := fun z : P × E × ℝ => (z.2.2,z.1,0,z.2.1)) (by fun_prop)
  refine ⟨fun p y t => (Y p y t).2.2,hs.snd.snd,fun p y => ?_,fun p y t => ?_⟩
  · exact congrArg (fun u : P × ℝ × E => u.2.2) (hi p y)
  have he : (p,rate p*t,(Y p y t).2.2) = Y p y t :=
    Prod.ext (hp _ _ _).symm (Prod.ext (ht _ _ _).symm rfl)
  rw [he]
  exact snd_deriv (snd_deriv (hd p y t))

theorem forward (hX : ContDiff ℝ ∞ X) {B : ℝ≥0} (hl : LipschitzWith B X) :
    Nonempty (R.Forward X) := by
  obtain ⟨M,hM⟩ := R.drive_lip hl
  obtain ⟨f,hf,hi,ho⟩ := driven (rate := @Prod.snd (Vec q × ℝ) ℝ)
    (v := fun z : Driver q n d => R.pulse (lookup X z)) hM (R.drive_cd hX)
  exact ⟨⟨f,hf,hi,ho⟩⟩

end Plant
end Passage
end ReturnLaws
