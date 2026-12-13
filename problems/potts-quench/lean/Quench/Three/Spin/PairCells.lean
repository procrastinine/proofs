module

public import Quench.Three.Spin.WindowPower
public import Quench.Potts.Marks.Residual

/-!
# The finite two-spin trace on one pair of windows

At fixed macroscopic arc lengths each matrix element carries a
transfer factor and a translation phase. On a pair of windows both
converge uniformly. The only amplitude left in the limit is the
squared spin mass of that pair.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

abbrev PairIndex (n : ℕ) := (Fin n → Colour) × (Fin n → Colour)

variable {m : ℕ} (S : RowSpectrum Colour m)

def cell (p : Label × Label) : Finset (PairIndex m) :=
  Modular.window S p.1 ×ˢ Modular.window S p.2

theorem cell_disjoint : (Set.univ : Set (Label × Label)).PairwiseDisjoint (cell S) := by
  intro a _ b _ h
  apply disjoint_left.mpr
  intro p ha hb
  have h₁ := mem_product.mp ha
  have h₂ := mem_product.mp hb
  exact h (Prod.ext
    (((mem_window _ _ _).mp h₁.1).unique ((mem_window _ _ _).mp h₂.1))
    (((mem_window _ _ _).mp h₁.2).unique ((mem_window _ _ _).mp h₂.2)))

variable [NeZero m] (f : Colour → ℝ) (A : ℝ)

def atom (q : PairIndex m) := ‖S.spin f q.1 q.2‖^2 / A

theorem cell_sum (p : Label × Label) :
    ∑ q ∈ cell S p, atom S f A q = table S f A p := by
  rw [cell,sum_product,table]
  simp only [atom,Finset.sum_div]

def propagator (s t : ℕ) (q : PairIndex m) :=
  S.base normalization q.1 ^ s * S.base normalization q.2 ^ t

def charge (s t : ℕ) (q : PairIndex m) :=
  S.strength normalization f t s q.1 q.2 / A

def signal (s t k : ℕ) (q : PairIndex m) :=
  (charge S f A s t q : ℂ) * star (S.ratio q.1 q.2 ^ k)

theorem atom_propagator (s t : ℕ) (q : PairIndex m) :
    atom S f A q • propagator S s t q = charge S f A s t q := by
  rw [smul_eq_mul,atom,propagator,charge,strength]
  ring

theorem atom_signal (s t k : ℕ) (q : PairIndex m) :
    atom S f A q • ((propagator S s t q : ℂ) * star (S.ratio q.1 q.2 ^ k)) =
      signal S f A s t k q := by
  rw [signal,← atom_propagator,smul_eq_mul,Complex.ofReal_mul,mul_assoc,
    Complex.real_smul]

theorem charge_nonneg {A : ℝ} (hA : 0 < A) (s t : ℕ) (q : PairIndex m) :
    0 ≤ charge S f A s t q :=
  div_nonneg (S.strength_nonneg _ _ _ _ _ _) hA.le

theorem signal_norm {A : ℝ} (hA : 0 < A) (s t k : ℕ) (q : PairIndex m) :
    ‖signal S f A s t k q‖ = charge S f A s t q := by
  rw [signal,norm_mul,Complex.norm_of_nonneg (charge_nonneg S f hA s t q),
    norm_star,norm_pow,S.ratio_norm,one_pow,mul_one]

section Limits

variable {ι : Type*} {l : Filter ι} {n s t k : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {x y θ : ℝ} {w : Weights}

omit [∀ i, NeZero (n i)] in
theorem propagator_limit (hn : Tendsto n l atTop)
    (hs : Tendsto (fun i => (s i:ℝ)/n i) l (𝓝 x)) (hx : 0 < x)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 y)) (hy : 0 < y)
    (p : Label × Label) (q : ∀ i, PairIndex (n i))
    (hq : ∀ i, q i ∈ cell (S i) p) :
    Tendsto (fun i => propagator (S i) (s i) (t i) (q i)) l
      (𝓝 (exp (-(x*p.1.rate)) * exp (-(y*p.2.rate)))) := by
  have h₁ := window_rate (S := S) (x := fun i => (q i).1) (a := p.1) hn
    (fun i => (mem_product.mp (hq i)).1)
  have h₂ := window_rate (S := S) (x := fun i => (q i).2) (a := p.2) hn
    (fun i => (mem_product.mp (hq i)).2)
  exact (calibrated.base_limit hn hs hx h₁).mul (calibrated.base_limit hn ht hy h₂)

variable (h : HasTable l S f A w)
include h

theorem HasTable.atom_limit (p : Label × Label) :
    Tendsto (fun i => ∑ q ∈ cell (S i) p, atom (S i) f (A i) q) l (𝓝 (w p)) := by
  simp only [cell_sum]
  exact h p

theorem HasTable.charge_limit (hA : ∀ᶠ i in l, 0 < A i)
    (hn : Tendsto n l atTop)
    (hs : Tendsto (fun i => (s i:ℝ)/n i) l (𝓝 x)) (hx : 0 < x)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 y)) (hy : 0 < y) (p : Label × Label) :
    Tendsto (fun i => ∑ q ∈ cell (S i) p, charge (S i) f (A i) (s i) (t i) q) l
      (𝓝 (w p * (exp (-(x*p.1.rate)) * exp (-(y*p.2.rate))))) := by
  let F := fun i => cell (S i) p
  have hf := fibres_fst l F
  have hd := propagator_limit (S := fun a : Fibres F => S a.1) (hn.comp hf)
    (hs.comp hf) hx (ht.comp hf) hy p (fun a => a.2.val) (fun a => a.2.property)
  have hb := fibres_limit (s := F) (fun i => atom (S i) f (A i))
    (fun i => propagator (S i) (s i) (t i))
    (hA.mono fun _ hi _ _ => div_nonneg (sq_nonneg _) hi.le) (h.atom_limit p) hd
  simp only [atom_propagator] at hb
  exact hb


def bareWave (x y θ : ℝ) (p : Label × Label) :=
  (↑(exp (-(x*p.1.rate)) * exp (-(y*p.2.rate))) : ℂ) *
    Complex.exp ((θ:ℂ) * Complex.I * ((p.1.spin:ℂ)-p.2.spin))

theorem HasTable.signal_limit (hA : ∀ᶠ i in l, 0 < A i)
    (hn : Tendsto n l atTop)
    (hs : Tendsto (fun i => (s i:ℝ)/n i) l (𝓝 x)) (hx : 0 < x)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 y)) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/n i) l (𝓝 (θ/(2*π)))) (p : Label × Label) :
    Tendsto (fun i => ∑ q ∈ cell (S i) p, signal (S i) f (A i) (s i) (t i) (k i) q) l
      (𝓝 ((w p:ℂ) * bareWave x y θ p)) := by
  let F := fun i => cell (S i) p
  have hf := fibres_fst l F
  have hd := propagator_limit (S := fun a : Fibres F => S a.1) (hn.comp hf)
    (hs.comp hf) hx (ht.comp hf) hy p (fun a => a.2.val) (fun a => a.2.property)
  have he := window_phase_limit (S := fun a : Fibres F => S a.1)
    (x := fun a => a.2.val.1) (y := fun a => a.2.val.2) (a := p.1) (b := p.2)
    (hk.comp hf) (fun a => (mem_product.mp a.2.property).1)
    (fun a => (mem_product.mp a.2.property).2)
  have hb := fibres_limit (s := F) (fun i => atom (S i) f (A i))
    (fun i q => (propagator (S i) (s i) (t i) q : ℂ) *
      star ((S i).ratio q.1 q.2 ^ k i))
    (hA.mono fun _ hi _ _ => div_nonneg (sq_nonneg _) hi.le) (h.atom_limit p)
    (((Complex.continuous_ofReal.tendsto _).comp hd).mul he)
  simp only [atom_signal] at hb
  rw [Complex.real_smul] at hb
  exact hb

end Limits

theorem bare_exponential (a : Label) (r : ℝ) :
    exp (-(r/(2*π)*a.rate)) = exp (r/15) * exp (-r * energy a) := by
  rw [← exp_add,energy]
  congr 1
  have h := Real.pi_pos
  field_simp
  ring

theorem bareWave_eq (r t θ : ℝ) (p : Label × Label) :
    bareWave (r/(2*π)) (t/(2*π)) θ p =
      ↑(exp ((r+t)/15)) * kernel r t θ p := by
  rw [bareWave,bare_exponential,bare_exponential,kernel]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    ← Complex.exp_add,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
  congr 1
  ring

end Quench.Potts.Three.Magnetic
