module

public import Quench.Thermal.Towers.Kernel

/-!
# The four chiral readings

Upon weighting the columns, a test at the other offset gives the
identity at negative frequency and a positive transition up to sign
at positive frequency. A test at its own offset has zero positive
frequency. The upper offset also yields the signed transition.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

def adjust (o : Offsets) (j : ℕ) (f : ℕ → ℝ) (i : ℕ) := o.ell j * f i / o.ell i

def posColumn (o : Offsets) (a l : ℝ) (j : ℕ) :=
  o.adjust j (plus (o.trial a 0 j) l)

def negColumn (o : Offsets) (a l : ℝ) (j : ℕ) :=
  o.adjust j (minus (o.trial a 0 j) l)

variable (o : Offsets)

theorem pos_same (a : ℝ) (j : ℕ) : o.posColumn a a j = fun _ => 0 := by
  rw [posColumn,o.plus_same]
  funext i
  simp [adjust]

theorem neg_cross {a l : ℝ} (ha : a+l = o.B) (j : ℕ) :
    o.negColumn a l j = spike j := by
  rw [negColumn,o.minus_cross ha]
  funext i
  by_cases hi : i = j
  · subst i
    simp [adjust,spike,(o.ell_power.pos j).ne']
  simp [adjust,spike,hi]

private theorem pos_formula {a l : ℝ} (ha : a+l = o.B) (hl : 0 < l) (j i : ℕ) :
    o.posColumn a l j i = (sin (π*(1-a+l))/π) *
      R (1+2*l-o.B) (2*l) i * R o.B o.c i * betaTerm o.c (i+2*l) j := by
  have hv : 0 < (i:ℝ)+(1-a+l) := by linarith [o.B_mem.2,Nat.cast_nonneg (α := ℝ) i]
  have hx : 0 < (i:ℝ)+(1-a+l)+o.B-1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [posColumn,adjust,o.plus_trial,o.kernel_eq (nonPole_pos hv) (nonPole_pos hx),
    show (i:ℝ)+(1-a+l)+o.B-1 = i+2*l by linarith,
    show Gamma ((i:ℝ)+(1-a+l)) = G (1+2*l-o.B) i by rw [G,show 1-a+l=1+2*l-o.B by linarith],
    show Gamma (i+2*l) = G (2*l) i from rfl,betaTerm]
  have h1 := G_pos o.B_mem.1 j
  have h2 := G_pos o.B_mem.1 i
  unfold ell R
  field_simp

theorem pos_lower (j : ℕ) : o.posColumn o.β o.α j = o.P j := by
  funext i
  rw [o.pos_formula (show o.β+o.α=o.B by unfold B;ring) o.positive,
    show 1-o.β+o.α = o.c by unfold c δ;ring]
  rfl

theorem pos_upper (j : ℕ) : o.posColumn o.α o.β j = fun i => -o.Q j i := by
  funext i
  rw [o.pos_formula (show o.α+o.β=o.B from rfl) o.β_pos,
    show π*(1-o.α+o.β) = π*o.δ+π by unfold δ;ring,sin_add_pi]
  have he : sin (π*o.δ) = sin (π*o.c) := by
    rw [c,show π*(1-o.δ) = π-π*o.δ by ring,sin_pi_sub]
  rw [he]
  unfold Q D amp k
  ring

private theorem reflected_gamma {a : ℝ} (_ha : a ∈ Ioo 0 1) (i : ℕ) :
    Gamma (-(i:ℝ)-a) * G (1+a) i = π / (-((-1)^i * sin (π*a))) := by
  have hh := Gamma_mul_Gamma_one_sub (-(i:ℝ)-a)
  rw [reflected_sine,show 1-(-(i:ℝ)-a) = i+(1+a) by ring] at hh
  exact hh

private theorem neg_ratio (i : ℕ) :
    sin (π*(o.β+o.β))/π * (Gamma (1-(o.β+o.β)-i) / Gamma (-(i:ℝ)-o.δ)) =
      -o.k * R (1+o.δ) (2*o.β) i := by
  have hp : o.p ∈ Ioo 0 1 := ⟨o.p_pos,o.p_lt.trans o.δ_mem.2⟩
  have h1 := reflected_gamma hp i
  have h2 := reflected_gamma o.δ_mem i
  have hu := G_pos (by linarith [hp.1] : 0 < 1+o.p) i
  have hv := G_pos (by linarith [o.δ_mem.1] : 0 < 1+o.δ) i
  have hj := sine_pos hp
  have hk := sine_pos o.δ_mem
  have hπ := pi_pos
  have he : sin (π*o.c) = sin (π*o.δ) := by
    rw [c,show π*(1-o.δ) = π-π*o.δ by ring,sin_pi_sub]
  rw [show 1-(o.β+o.β)-(i:ℝ)= -i-o.p by unfold p;ring,
    show π*(o.β+o.β) = π*o.p+π by unfold p;ring,sin_add_pi,
    (eq_div_iff hu.ne').mpr h1,(eq_div_iff hv.ne').mpr h2,k,he,R,
    show 2*o.β = 1+o.p by unfold p;ring]
  field_simp

theorem neg_upper (j : ℕ) : o.negColumn o.β o.β j = o.E j := by
  funext i
  have hn : 1-(o.β+o.β)-(i:ℝ)+o.B-1 = -i-o.δ := by unfold B δ;ring
  have hu : NonPole (1-(o.β+o.β)-(i:ℝ)+o.B-1) := by rw [hn];exact nonPole_neg o.δ_mem i
  have hx : NonPole (1-(o.β+o.β)-(i:ℝ)) := by
    rw [show 1-(o.β+o.β)-(i:ℝ) = -i-o.p by unfold p;ring]
    exact nonPole_neg ⟨o.p_pos,o.p_lt.trans o.δ_mem.2⟩ i
  rw [negColumn,adjust,o.minus_trial,o.kernel_eq hx hu,hn,E,amp,o.β_shift,betaTerm]
  have h1 := G_pos o.B_mem.1 j
  have h2 := G_pos o.B_mem.1 i
  have hh := o.neg_ratio i
  rw [mul_div_assoc (R o.B 1 j),← mul_div_assoc _ (R o.B 1 j * _),mul_left_comm (_ / π),
    hh]
  unfold ell R
  field_simp

end Offsets

end Quench.Tower
end
