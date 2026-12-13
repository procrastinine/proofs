module

public import Quench.Thermal.Towers.Columns

/-!
# The symmetric and antisymmetric Fourier equations

After inserting one sine and one cosine test, exchanging the two
polynomial indices separates a symmetric equation from an
antisymmetric one. The two equations will give the source and
intertwining identities respectively.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {o : Offsets} {ν μ : Matrix} {f g : ℕ → ℝ} {v a l : ℝ}

theorem pair_last (ν D : Matrix) (j r : ℕ) : pair ν (D j) (spike r) = push D ν j r := by
  have hs : Function.support (term ν (tensor (D j) (spike r))) ⊆ Set.range (fun i => (i,r)) := by
    rintro ⟨i,k⟩ h
    have hk : k = r := by
      by_contra hn
      apply h
      simp [term,tensor,spike,hn]
    exact ⟨i,Prod.ext rfl hk.symm⟩
  have hi : Function.Injective (fun i : ℕ => (i,r)) := fun _ _ h => (Prod.mk.inj h).1
  rw [pair,total,← hi.tsum_eq hs,push]
  exact tsum_congr fun _ => by simp [term,tensor,spike,mul_comm]

theorem pair_minus (ν : Matrix) (f g : ℕ → ℝ) :
    pair ν (fun i => -f i) g = -pair ν f g := by
  simp only [pair,total,term,tensor,neg_mul,mul_neg,tsum_neg]

theorem pair_zero_left (ν : Matrix) (g : ℕ → ℝ) : pair ν (fun _ => 0) g = 0 := by
  simp [pair,total,term,tensor]

theorem Offsets.adjust_pair (o : Offsets) (ν : Matrix) (j r : ℕ) (f g : ℕ → ℝ) :
    (o.ell j * o.ell r) * pair ν f g =
      pair (o.weight ν) (o.adjust j f) (o.adjust r g) := by
  rw [pair,pair,total,total,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [term,term,tensor,tensor,weight,adjust,adjust]
  have hi := o.ell_power.pos p.1
  have hk := o.ell_power.pos p.2
  field_simp

theorem Positive.read_pair {K U : ℝ → ℝ} (h : Positive ν) (hw : Moment ν (powWeight v))
    (hK : o.Valid v K) (hU : o.Valid v U) (hl : o.Family l) :
    pair ν (read K l (-1)) (read U l 1) =
      (pair ν (minus K l) (minus U l) - pair ν (plus K l) (plus U l)) +
      (pair ν (minus K l) (plus U l) - pair ν (plus K l) (minus U l)) := by
  have h1 := h.test hw (hK.minus hl) (hU.minus hl)
  have h2 := h.test hw (hK.plus hl) (hU.plus hl)
  have h3 := h.test hw (hK.minus hl) (hU.plus hl)
  have h4 := h.test hw (hK.plus hl) (hU.minus hl)
  unfold pair
  rw [← h1.total_sub h2,← h3.total_sub h4,← (h1.sub h2).total_add (h3.sub h4)]
  exact total_congr _ fun _ _ => by simp only [tensor,read];ring

namespace Offsets

def evenBlock (o : Offsets) (ν : Matrix) (a l : ℝ) (j r : ℕ) :=
  pair (o.weight ν) (o.negColumn a l j) (o.negColumn a l r) -
    pair (o.weight ν) (o.posColumn a l j) (o.posColumn a l r)

def oddBlock (o : Offsets) (ν : Matrix) (a l : ℝ) (j r : ℕ) :=
  pair (o.weight ν) (o.negColumn a l j) (o.posColumn a l r) -
    pair (o.weight ν) (o.posColumn a l j) (o.negColumn a l r)

theorem block_eq (hν : Positive ν) (hw : Moment ν (powWeight v))
    (hv : v ∈ Ioo 0 o.B) (ha : o.Family a) (hl : o.Family l) (j r : ℕ) :
    o.ell j * o.ell r * pair ν (read (o.trial a 0 j) l (-1)) (read (o.trial a 0 r) l 1) =
      o.evenBlock ν a l j r + o.oddBlock ν a l j r := by
  have ht := hv.2.trans o.B_mem.2
  rw [hν.read_pair hw ((generated ha hv 0 j).valid ht.le) ((generated ha hv 0 r).valid ht.le) hl,
    mul_add,mul_sub,mul_sub,o.adjust_pair,o.adjust_pair,o.adjust_pair,o.adjust_pair]
  rfl

theorem even_symm (hν : Positive ν) (a l : ℝ) (j r : ℕ) :
    o.evenBlock ν a l j r = o.evenBlock ν a l r j := by
  have h := o.weight_positive hν
  rw [evenBlock,evenBlock,h.pair_symm (o.negColumn a l j),
    h.pair_symm (o.posColumn a l j)]

theorem odd_swap (hν : Positive ν) (a l : ℝ) (j r : ℕ) :
    o.oddBlock ν a l j r = -o.oddBlock ν a l r j := by
  have h := o.weight_positive hν
  rw [oddBlock,oddBlock,neg_sub,h.pair_symm (o.negColumn a l j),
    h.pair_symm (o.posColumn a l j)]

end Offsets

def Harmonics (o : Offsets) (ν μ : Matrix) :=
  ∀ a b, response o ν μ (-1) 1 (Offsets.raw a) (Offsets.raw b) = 0

theorem Samples.blocks (h : Samples o ν μ v) (hf : Harmonics o ν μ)
    (ha : o.Family a) (j r : ℕ) :
    o.evenBlock ν a o.α j r + o.evenBlock μ a o.β j r = 0 ∧
    o.oddBlock ν a o.α j r + o.oddBlock μ a o.β j r = 0 := by
  have he (j r : ℕ) :
      o.evenBlock ν a o.α j r + o.oddBlock ν a o.α j r +
      (o.evenBlock μ a o.β j r + o.oddBlock μ a o.β j r) = 0 := by
    have ht := h.extend (Offsets.generated ha h.exponent 0 j)
      (Offsets.generated ha h.exponent 0 r) hf
    rw [← Offsets.block_eq h.lower h.low h.exponent ha o.low,
      ← Offsets.block_eq h.upper h.high h.exponent ha o.high,← mul_add]
    unfold response at ht
    rw [ht,mul_zero]
  have hu := he r j
  rw [Offsets.even_symm h.lower _ _ r j,Offsets.odd_swap h.lower _ _ r j,
    Offsets.even_symm h.upper _ _ r j,Offsets.odd_swap h.upper _ _ r j] at hu
  constructor <;> linarith only [hu,he j r]

end Quench.Tower
end
