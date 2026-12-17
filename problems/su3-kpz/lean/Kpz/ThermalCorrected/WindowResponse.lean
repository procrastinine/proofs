import Kpz.ThermalCorrected.IntervalEnergy

/-!
# A physical response trial from short-interval matrices

For the wave of length s to the sixteenth power, checking the train
with accuracy s to the minus fifty-seventh power suffices once s
exceeds a fixed constant. This remains true when both ends have
fixed but arbitrary widths.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {l j e : ℕ}
    {P : Steps (Joint α d (n+1))}

variable {L w s : ℕ}

def responsePrice (η : Bond d) (e : ℕ) (B : ℝ) :=
  1+(2*(e:ℝ)+1)*(2*((2*(e:ℝ)+1)*‖η.h‖)+B)

private lemma precision {A : ℝ} (ha : 0 ≤ A) (hs : 1 ≤ s) (hc : 17*A ≤ s)
    (hn : n+1 ≤ 8*((s^4)^4)) (he : 0 ≤ ε) (hd : ε*(s:ℝ)^57 ≤ 1) :
    (2*((n+1:ℕ):ℝ)+1)*A*ε*(s:ℝ)^40 ≤ 1 := by
  have ht : ((n+1:ℕ):ℝ) ≤ 8*(s:ℝ)^16 := by
    rw [← pow_mul] at hn
    exact_mod_cast hn
  have hs' : 1 ≤ (s:ℝ)^16 := one_le_pow₀ (by exact_mod_cast hs)
  calc
    _ ≤ (17*(s:ℝ)^16)*A*ε*(s:ℝ)^40 := by gcongr;linarith
    _ = 17*A*(s:ℝ)^16*ε*(s:ℝ)^40 := by ring
    _ ≤ (s:ℝ)*(s:ℝ)^16*ε*(s:ℝ)^40 := by gcongr
    _ = ε*(s:ℝ)^57 := by ring
    _ ≤ 1 := hd

def SingleRow.of_windows (T : M α) (i : ℕ → Fin (edges n)) (k : ℝ)
    {P : Steps (Joint α d (edges n+1))}
    {X Y : ℕ → Joint α d (edges n+1)}
    (hp : IntervalLocal P) (hc : Consistent P e ε) (he : 1 ≤ e)
    (hε : 0 ≤ ε) (hd : ε*(s:ℝ)^57 ≤ 1) (hB : 0 ≤ B)
    (hL : L ≤ 2*e) (hl : L ≤ edges n+1) (hw : w ≤ n)
    (hs : 1 ≤ s) (ht : 17*responsePrice η e (2*B) ≤ s)
    (hi : CentralBlock i ((s^4)^4) (s^4+w)) (hn : edges n+1 ≤ 8*((s^4)^4))
    (hx : InBall (endSite false (edges n)) (2*w) (X 0))
    (hy : InBall (endSite true (edges n)) (2*w) (Y (edges n+1)))
    (hh : (X 0)ᴴ = X 0) (hg : (Y (edges n+1))ᴴ = Y (edges n+1))
    (hb : ∀ j ≤ edges n+1, ‖X j‖ + ‖Y j‖ ≤ B)
    (hu : Commute (X 0) (auxHom α _ T + siteHom α _ (∑ j : Fin (edges n+1), loc j q)))
    (hf : ∀ i j, j ≤ edges n+1 → i+L ≤ j → j ≤ i+2*e+1 →
      let H := energy (incrementAt η α (edges n)) i j
      ‖(P i j:Joint α d (edges n+1))*(H + X i) - (H + Y j)*P i j‖ ≤ ε) :
    SingleRow η q (B+↑(2*w)*‖η.h‖) k s (s^4) ((s^4)^4) :=
  SingleRow.of_local (Window.row (Window.truncate P e) 0 (edges n+1)) k hi hw hn hx hy hh hg
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb _ (Nat.zero_le _)))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb _ le_rfl)) hu
    (by
      have h₀ (a b : ℕ) (ha : a ≤ edges n+1) (hb' : b ≤ edges n+1) :
          ‖X a‖ + ‖Y b‖ ≤ 2*B := by
        linarith [hb a ha,hb b hb',norm_nonneg (Y a),norm_nonneg (X b)]
      refine (mul_le_mul_of_nonneg_right
        (interval_train (η:=η) (X:=X) (Y:=Y) hp hc he hε
          (by positivity : 0 ≤ 2*B) hL hl ?_) (by positivity)).trans ?_
      · exact fun i j hj hu hv => ⟨hf i j hj hu hv,h₀ i j (by omega) hj⟩
      · exact precision (by positivity) hs ht hn hε hd)

end Kpz.ThermalTransport.FiniteRow

