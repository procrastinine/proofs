import Kpz.Fluctuation.RandomAction

/-!
# Exponential tests as continuous functions

An interval exponential gives a unitary test. On the spectrum it
becomes a function of modulus one. Addition in the exponential
parameter is exactly multiplication of functions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

def basicTest (hF : Basic F) : TestSeq d :=
  ⟨fun N => emb (b N) (L N) (F N),b,L,F,hb,hL,hF,fun _ => rfl⟩

lemma basicTest_val (hF : Basic F) (N : ℕ) :
    (basicTest hb hL hF).val N = emb (b N) (L N) (F N) := rfl

lemma asFunction_mul (x y : TestSeq d) :
    asFunction (times x y) = asFunction x * asFunction y := by
  let X : observables d := ⟨multiplier x,test_observable x⟩
  let Y : observables d := ⟨multiplier y,test_observable y⟩
  have he : (⟨multiplier (times x y),test_observable _⟩ : observables d) = X*Y :=
    Subtype.ext (multiplier_mul x y)
  exact (congrArg (symbol d) he).trans (map_mul (symbol d) X Y)

lemma asFunction_adj (x : TestSeq d) : asFunction (adj x) = star (asFunction x) := by
  let X : observables d := ⟨multiplier x,test_observable x⟩
  have he : (⟨multiplier (adj x),test_observable _⟩ : observables d) = star X :=
    Subtype.ext (multiplier_star x).symm
  exact (congrArg (symbol d) he).trans ((symbol d).map_star' X)

lemma asFunction_one (d : ℕ) [NeZero d] : asFunction (vacuum d) = 1 := by
  have h : multiplier (vacuum d) = 1 :=
    observable_ext (test_observable _) ((observables d).one_mem)
      (multiplier_vacuum (vacuum d))
  have he : (⟨multiplier (vacuum d),test_observable _⟩ : observables d) = 1 := Subtype.ext h
  exact (congrArg (symbol d) he).trans (map_one (symbol d))

lemma asFunction_one_apply (d : ℕ) [NeZero d] (ω : Points d) : asFunction (vacuum d) ω = 1 := by
  rw [asFunction_one,ContinuousMap.one_apply]

lemma basicTest_mul {G : Window d L} (hF : Basic F) (hG : Basic G) :
    basicTest hb hL (hF.mul hG) = times (basicTest hb hL hF) (basicTest hb hL hG) := by
  apply Subtype.ext
  funext N
  rw [times_val,basicTest_val,basicTest_val,basicTest_val,product_emb]

lemma basicTest_one (d : ℕ) [NeZero d] : basicTest hb hL (Basic.one (d:=d)) = vacuum d := by
  apply Subtype.ext
  funext N
  exact Kpz.TraceState.setting_emb_one _ _

namespace Pulse

def spinTest (p : Pulse d L) (t : ℝ) :=
  basicTest hb hL (Basic.spin p.fits ⟨_,p.scales⟩ p.herm p.centered t)

def character (p : Pulse d L) (t : ℝ) := asFunction (spinTest hb hL p t)

lemma spinTest_val (p : Pulse d L) (t : ℝ) (N : ℕ) :
    (spinTest hb hL p t).val N = emb (b N) (L N) (wave (p.fits N) p.q (t/N)) := rfl

lemma spinTest_add (p : Pulse d L) (s t : ℝ) :
    spinTest hb hL p (s+t) = times (spinTest hb hL p s) (spinTest hb hL p t) := by
  apply Subtype.ext
  funext N
  rw [times_val,spinTest_val,spinTest_val,spinTest_val,product_emb,add_div,wave,
    Kpz.Singlet.expI_add]
  rfl

lemma spinTest_adj (p : Pulse d L) (t : ℝ) :
    spinTest hb hL p (-t) = adj (spinTest hb hL p t) := by
  apply Subtype.ext
  funext N
  rw [adj_val,spinTest_val,spinTest_val,adjoint_emb,neg_div,wave,wave,
    Kpz.Singlet.expI_conjTranspose (by rw [prefix_adj,p.herm])]

lemma spinTest_zero (p : Pulse d L) : spinTest hb hL p 0 = vacuum d := by
  apply Subtype.ext
  funext N
  rw [spinTest_val,zero_div,wave,Kpz.Singlet.expI_zero,Kpz.TraceState.setting_emb_one]
  rfl

lemma character_add (p : Pulse d L) (s t : ℝ) (ω : Points d) :
    character hb hL p (s+t) ω = character hb hL p s ω * character hb hL p t ω := by
  rw [character,spinTest_add,asFunction_mul]
  rfl

lemma character_zero (p : Pulse d L) (ω : Points d) : character hb hL p 0 ω = 1 := by
  rw [character,spinTest_zero,asFunction_one_apply]

lemma character_norm (p : Pulse d L) (t : ℝ) (ω : Points d) : ‖character hb hL p t ω‖ = 1 := by
  have he := character_add hb hL p t (-t) ω
  rw [add_neg_cancel,character_zero,character,character,spinTest_adj,asFunction_adj] at he
  change (1:ℂ) = character hb hL p t ω * conj (character hb hL p t ω) at he
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  have h := congrArg Complex.re he
  simp only [Complex.one_re,Complex.ofReal_re] at h
  nlinarith [norm_nonneg (character hb hL p t ω)]

lemma character_pow (p : Pulse d L) (t : ℝ) (ω : Points d) (n : ℕ) :
    character hb hL p (n*t) ω = character hb hL p t ω ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,character_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,character_add,ih,pow_succ]

end Pulse

end Kpz.Fluctuation
