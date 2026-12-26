import Kpz.Fluctuation.Gaussian
import Kpz.Fluctuation.Linear

/-!
# Convergence on the algebra of bounded measurements

Products of waves form a spanning set. Linearity and the joint
characteristic function therefore determine the limiting trace on
the entire algebra, including adjoints.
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

open Kpz.Singlet

inductive WavePolynomial : Window d L → Prop
  | word (l : List (Pulse d L)) : WavePolynomial (fun N => Pulse.product l N)
  | add {X Y : Window d L} (hx : WavePolynomial X) (hy : WavePolynomial Y) :
      WavePolynomial (fun N => X N + Y N)
  | smul {X : Window d L} (c : ℂ) (hx : WavePolynomial X) : WavePolynomial (fun N => c • X N)

variable {X Y : Window d L}

omit [NeZero d] in
lemma WavePolynomial.mul (hx : WavePolynomial X) (hy : WavePolynomial Y) :
    WavePolynomial (fun N => X N * Y N) := by
  induction hx with
  | word l =>
    induction hy with
    | word m =>
      simpa only [Pulse.product,List.map_append,List.prod_append] using WavePolynomial.word (l++m)
    | add _ _ h g => simp only [mul_add]; exact h.add g
    | smul c _ h => simp only [Matrix.mul_smul]; exact h.smul c
  | add _ _ h g => simp only [add_mul]; exact h.add g
  | smul c _ h => simp only [Matrix.smul_mul]; exact h.smul c

omit [NeZero d] in
lemma wave_smul (h : k ≤ n) (q : Mat (Fin d)) (s t : ℝ) :
    wave h ((s:ℂ) • q) t = wave h q (s*t) := by
  simp only [wave,spinSum,loc_smul,← Finset.smul_sum,expI,← Complex.coe_smul,
    smul_smul,Complex.ofReal_mul]
  rw [mul_comm Complex.I,mul_left_comm,mul_assoc]

omit [NeZero d] in
lemma WavePolynomial.spin {M : ℕ → ℕ} (h : ∀ N, M N ≤ L N) (hM : Sized M)
    {q : Mat (Fin d)} (hq : qᴴ = q) (h₀ : ntr q = 0) (t : ℝ) :
    WavePolynomial (fun N => wave (h N) q (t / (N:ℝ))) := by
  obtain ⟨m,hm⟩ := hM
  let p : Pulse d L := ⟨M,h,m,hm,(t:ℂ) • q,by simp [hq],by rw [ntr_smul,h₀,mul_zero]⟩
  simpa only [Pulse.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Pulse.act,p,wave_smul,div_eq_mul_inv] using WavePolynomial.word [p]

omit [NeZero d] in
lemma WavePolynomial.adj (hx : WavePolynomial X) : WavePolynomial (fun N => (X N)ᴴ) := by
  induction hx with
  | word l =>
    induction l with
    | nil => simpa [Pulse.product] using WavePolynomial.word (d := d) (L := L) []
    | cons p l ih =>
      have ha : WavePolynomial (fun N => (p.act N)ᴴ) := by
        have hh (N : ℕ) : (spinSum (p.fits N) p.q)ᴴ = spinSum (p.fits N) p.q := by
          rw [prefix_adj,p.herm]
        simp only [Pulse.act,wave,expI_conjTranspose (hh _)]
        simpa only [wave,neg_div,one_div] using
          WavePolynomial.spin p.fits ⟨_,p.scales⟩ p.herm p.centered (-1)
      simp only [Pulse.product,List.map_cons,List.prod_cons,conjTranspose_mul]
      exact ih.mul ha
  | add _ _ h g => simp only [conjTranspose_add]; exact h.add g
  | smul c _ h => simp only [conjTranspose_smul]; exact h.smul _

omit [NeZero d] in
lemma Basic.expand (h : Basic X) : WavePolynomial X := by
  induction h with
  | one => exact WavePolynomial.word []
  | spin e he hq hc t => exact WavePolynomial.spin e he hq hc t
  | smul c _ ih => exact ih.smul _
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | adj _ h => exact h.adj

lemma Basic.trace_limit (h : Basic X) (hL : Sized L) :
    ∃ c, Tendsto (fun N => ntr (X N)) atTop (𝓝 c) := by
  obtain ⟨a,ha⟩ := hL
  have hp := h.expand
  clear h
  induction hp with
  | word l => exact ⟨_,Pulse.characteristic l ha⟩
  | add _ _ h g =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨b,hb⟩ := g
    simp only [ntr_add]
    exact ⟨_,hc.add hb⟩
  | smul c _ ih =>
    obtain ⟨b,hb⟩ := ih
    simp only [ntr_smul]
    exact ⟨_,hb.const_mul c⟩

end Kpz.Fluctuation
