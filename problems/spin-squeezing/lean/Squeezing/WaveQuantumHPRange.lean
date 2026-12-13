module

public import Squeezing.WaveQuantumHPWeight

@[expose] public section

/-!
# Occupation changes in a local operator
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

def Within (i j : ι) (R : ℝ) (v : Config ι → ℂ) :=
  ∀ m, v m ≠ 0 → (m i:ℝ) ≤ R ∧ (m j:ℝ) ≤ R

def Moves (i j : ι) (r : ℝ) (A : Observable ι ℂ) :=
  ∀ {v : Config ι → ℂ} {R : ℝ}, Within i j R v → Within i j (R+r) (A v)

theorem Within.mono (h : Within i j R v) (hr : R ≤ L) : Within i j L v :=
  fun m hm => ⟨((h m hm).1.trans hr),((h m hm).2.trans hr)⟩

theorem Within.add (h : Within i j R u) (h' : Within i j R v) : Within i j R (u+v) := by
  intro m hm
  by_cases hu : u m=0
  · exact h' m (by simpa [hu] using hm)
  exact h m hu

theorem Within.scale (h : Within i j R v) (z : ℂ) : Within i j R (z • v) :=
  fun m hm => h m (fun he => hm (by simp [he]))

theorem Moves.add (h : Moves i j c A) (h' : Moves i j c B) : Moves i j c (A+B) :=
  fun hv => (h hv).add (h' hv)

theorem Moves.sub (h : Moves i j c A) (h' : Moves i j c B) : Moves i j c (A-B) := by
  intro v R hv
  simpa only [neg_one_smul,sub_eq_add_neg,LinearMap.add_apply,LinearMap.neg_apply]
    using (h hv).add ((h' hv).scale (-1))

theorem Moves.scale (h : Moves i j c A) (z : ℂ) : Moves i j c (z • A) :=
  fun hv => (h hv).scale _

theorem Moves.mul (h : Moves i j c A) (h' : Moves i j d B) : Moves i j (d+c) (A*B) := by
  intro v R hv
  rw [←add_assoc,mul_apply_eq_comp]
  exact h (h' hv)

theorem Moves.mono (h : Moves i j c A) (he : c ≤ d) : Moves i j d A :=
  fun hv => (h hv).mono (add_le_add_right he _)

theorem moves_shift (i j l : ι) (f : ℕ → ℝ) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, (n:ℝ) ≤ (α n:ℝ)+c) : Moves i j c (shift l α f) := by
  intro v R hv m hm
  have hq : v (jump l α m) ≠ 0 := fun he => hm (by simp [shift_apply,he])
  have he (o : ι) : (m o:ℝ) ≤ (jump l α m o:ℝ)+c := by
    by_cases hol : l=o
    · subst o
      rw [jump_at]
      exact h _
    rw [jump_other hol]
    exact le_add_of_nonneg_right hc
  exact ⟨(he i).trans (add_le_add_left (hv _ hq).1 _),
    (he j).trans (add_le_add_left (hv _ hq).2 _)⟩

theorem moves_fixed (i j l : ι) (f : ℕ → ℝ) :
    Moves i j 0 (shift l id f) := moves_shift _ _ _ _ le_rfl (fun _ => le_add_of_nonneg_right le_rfl)

theorem moves_raise (i j l : ι) (f : ℕ → ℝ) :
    Moves i j 1 (shift l (fun n => n+1) f) :=
  moves_shift _ _ _ _ zero_le_one (fun _ => by push_cast; linarith)

theorem moves_lower (i j l : ι) (f : ℕ → ℝ) :
    Moves i j 1 (shift l (fun n => n-1) f) :=
  moves_shift _ _ _ _ zero_le_one (fun n => by exact_mod_cast (by omega : n ≤ n-1+1))

theorem inside (i j : ι) (R : ℝ) (v : Config ι → ℂ) :
    Within i j (R/2) (v-outside i j R v) := by
  intro m hm
  rw [Pi.sub_apply,outside] at hm
  split at hm
  · simp at hm
  next he =>
    exact ⟨(lt_of_not_ge (not_or.mp he).1).le,(lt_of_not_ge (not_or.mp he).2).le⟩

end HP
end Spin
end Squeezing.WaveQuantum
