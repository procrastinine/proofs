module

public import Kpz.Profile.WavePainleveResidual

/-!
# Enclosures used in the comparison principle

On the left the linearized equation has a positive coefficient even
when the true solution is only known to be at least one. In the
transition region the estimate compares two nearby trial functions.
The remaining bounds control the tails of the Lax products.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

open Polynomial

structure Safe (s y : ℝ) : Prop where
  lower : -1/1000 ≤ y
  upper : y ≤ 9
  separate : (s ≤ -8 ∧ 7/4 ≤ y ∧ -1 ≤ s + 2*y^2) ∨
    (-8 ≤ s ∧ 1/5 ≤ y ∧ 1/4 ≤ s + 6*y^2) ∨ 1/2 ≤ s
  far : s ≤ -20 → 31/10 ≤ y
  near : s ≤ -9 → 201/100 ≤ y
  right : 36 ≤ s → y ≤ 1/10^60

def ranges (c l u : ℤ) : Bool :=
  let d := unitScale
  decide (-d ≤ 1000*l ∧ u ≤ 9*d ∧
    ((c+1 ≤ -32 ∧ 7*d ≤ 4*l ∧ -4*d^2 ≤ (c-1)*d^2+8*l^2) ∨
      (-32 ≤ c-1 ∧ d ≤ 5*l ∧ d^2 ≤ (c-1)*d^2+24*l^2) ∨ 2 ≤ c-1) ∧
    (-80 < c-1 ∨ 31*d ≤ 10*l) ∧ (-36 < c-1 ∨ 201*d ≤ 100*l) ∧
    (c+1 < 144 ∨ 10^60*u ≤ d))

private lemma scaled {y l d : ℝ}
    (hy : l ≤ y*d) (hl : 0 ≤ l) : l^2 ≤ y^2*d^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ hl hy _

private lemma bounds {s y c l u d : ℝ} (hd : 0 < d)
    (hs : |4*s-c| ≤ 1) (hy : l ≤ y*d ∧ y*d ≤ u)
    (ha : -d ≤ 1000*l) (hb : u ≤ 9*d)
    (hc : (c+1 ≤ -32 ∧ 7*d ≤ 4*l ∧ -4*d^2 ≤ (c-1)*d^2+8*l^2) ∨
      (-32 ≤ c-1 ∧ d ≤ 5*l ∧ d^2 ≤ (c-1)*d^2+24*l^2) ∨ 2 ≤ c-1)
    (hf : -80 < c-1 ∨ 31*d ≤ 10*l) (hn : -36 < c-1 ∨ 201*d ≤ 100*l)
    (hr : c+1 < 144 ∨ 10^60*u ≤ d) : Safe s y := by
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  have hd₂ := pow_pos hd 2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [ha,hy.1]
  · exact (mul_le_mul_iff_left₀ hd).mp (hy.2.trans hb)
  · rcases hc with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|h
    · refine .inl ⟨by linarith only [h₁,hs₁],?_,?_⟩
      · apply (mul_le_mul_iff_left₀ hd).mp
        linarith only [h₂,hy.1]
      apply (mul_le_mul_iff_left₀ hd₂).mp
      linarith only [h₃,scaled hy.1 (by linarith only [h₂,hd]),
        mul_le_mul_of_nonneg_right hs₀ hd₂.le]
    · refine .inr (.inl ⟨by linarith only [h₁,hs₀],?_,?_⟩)
      · apply (mul_le_mul_iff_left₀ hd).mp
        linarith only [h₂,hy.1]
      apply (mul_le_mul_iff_left₀ hd₂).mp
      linarith only [h₃,scaled hy.1 (by linarith only [h₂,hd]),
        mul_le_mul_of_nonneg_right hs₀ hd₂.le]
    exact .inr (.inr (by linarith only [hs₀,h]))
  · intro h
    apply (mul_le_mul_iff_left₀ hd).mp
    rcases hf with hf|hf <;> linarith only [h,hy.1,hf,hs₀]
  · intro h
    apply (mul_le_mul_iff_left₀ hd).mp
    rcases hn with hn|hn <;> linarith only [h,hy.1,hn,hs₀]
  intro h
  apply (mul_le_mul_iff_left₀ hd).mp
  rcases hr with hr|hr <;> linarith only [h,hy.2,hr,hs₁]

def checkRanges (c : ℤ) (p : List ℤ) : Bool :=
  ranges c (head p - mass p.tail) (head p + mass p.tail)

theorem safe {s : ℝ} {p : List ℤ} {c : ℤ} (hs : |localTime c s| ≤ 1)
    (ht : checkRanges c p = true) : Safe s (value c p s) := by
  simp only [checkRanges, ranges, decide_eq_true_eq] at ht
  obtain ⟨ha,hb,hc,hf,hn,hr⟩ := ht
  have hu := abs_le.mp (mass_interval p hs)
  apply bounds (l:=((head p - ↑(mass p.tail):ℤ):ℝ)) (u:=((head p + ↑(mass p.tail):ℤ):ℝ))
    pos_unit hs
  · rw [value,div_mul_cancel₀ _ pos_unit.ne',Int.cast_sub,Int.cast_add,Int.cast_natCast]
    constructor <;> linarith only [hu.1,hu.2]
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hc
  · exact_mod_cast hf
  · exact_mod_cast hn
  · exact_mod_cast hr

end Kpz.Profile.Painleve
