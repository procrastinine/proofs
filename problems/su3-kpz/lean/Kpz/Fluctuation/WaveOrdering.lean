import Kpz.Fluctuation.Tests

/-!
# Commutativity in the limit

Changing the order of spin waves leaves the continuum profile
unchanged. Apply this fact to the trace of the squared commutator
to obtain commutativity in the limiting Hilbert norm.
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

variable {G H : Window d L}

lemma Pulse.ordered (l m k : List (Pulse d L)) (hL : Sized L) :
    Tendsto (fun N => ntr (product l N * (product m N * product k N)) -
      ntr (product l N * (product k N * product m N))) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := hL
  have e : variance (l ++ (m ++ k)) a = variance (l ++ (k ++ m)) a := by
    have he : profile (l ++ (m ++ k)) = profile (l ++ (k ++ m)) := by
      funext y
      simp only [profile,List.map_append,List.sum_append]
      rw [add_comm ((m.map _).sum)]
    rw [variance,variance,he]
  have h := (characteristic (l ++ (m ++ k)) ha).sub (characteristic (l ++ (k ++ m)) ha)
  rw [e,sub_self] at h
  simpa only [product,List.map_append,List.prod_append] using h

lemma WavePolynomial.ordered (h : WavePolynomial H) (f : WavePolynomial F)
    (g : WavePolynomial G) (hL : Sized L) :
    Tendsto (fun N => ntr (H N * (F N * G N)) - ntr (H N * (G N * F N))) atTop (𝓝 0) := by
  induction h with
  | add _ _ p q =>
    simpa only [Matrix.add_mul,ntr_add,add_sub_add_comm,add_zero] using p.add q
  | smul c _ p =>
    simpa only [Matrix.smul_mul,ntr_smul,← mul_sub,mul_zero] using p.const_mul c
  | word l =>
    induction f with
    | add _ _ p q =>
      simp only [Matrix.add_mul,Matrix.mul_add,ntr_add,add_sub_add_comm]
      simpa only [add_zero] using p.add q
    | smul c _ p =>
      simp only [Matrix.smul_mul,Matrix.mul_smul,ntr_smul,← mul_sub]
      simpa only [mul_zero] using p.const_mul c
    | word m =>
      induction g with
      | add _ _ p q =>
        simp only [Matrix.add_mul,Matrix.mul_add,ntr_add,add_sub_add_comm]
        simpa only [add_zero] using p.add q
      | smul c _ p =>
        simp only [Matrix.smul_mul,Matrix.mul_smul,ntr_smul,← mul_sub]
        simpa only [mul_zero] using p.const_mul c
      | word k => exact Pulse.ordered l m k hL

lemma commutator_small (f : Basic F) (g : Basic G) (hL : Sized L) (b : ℕ → ℤ) :
    Tendsto (fun N => ‖emb (b N) (L N) (F N * G N) - emb (b N) (L N) (G N * F N)‖)
      atTop (𝓝 0) := by
  have h := (((f.mul g).add ((g.mul f).smul (-1))).adj.expand).ordered f.expand g.expand hL
  simp only [neg_one_smul,← sub_eq_add_neg,← ntr_sub,← Matrix.mul_sub] at h
  have hh := (Complex.continuous_re.continuousAt.tendsto.comp h).sqrt
  rw [Complex.zero_re,Real.sqrt_zero] at hh
  refine hh.congr fun N => ?_
  rw [← emb_sub,norm_eq_sqrt_re_inner (𝕜:=ℂ),inner_emb]
  simp [ntr,Cfg]

lemma times_commute (x y : TestSeq d) :
    realize d (times x y) = realize d (times y x) := by
  obtain ⟨b,L,F,G,_,hL,hF,hG,he,hf⟩ := (istest x).common (istest y)
  rw [realize_eq,realize_eq,Strong.vec_eq]
  refine (commutator_small hF hG hL b).congr fun N => ?_
  change _ = ‖localProduct (x.val N) (y.val N)-localProduct (y.val N) (x.val N)‖
  rw [← he,← hf,product_emb,product_emb]

end Kpz.Fluctuation
