module

public import Mbl.Heisenberg.Rotation.Residual
public import Mbl.Heisenberg.Preparation.Scales
public import Mbl.Heisenberg.Trees.Theorem

/-!
# Insulating intervals from local initial data

A single ratio between the initial logarithmic error and regularity
scales works at every volume. On the successful field event, one
choice of basis serves simultaneously for all exterior chains.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

/-- The constants in the interval estimate can be chosen using only
the uniform tree estimates and the preliminary interaction radius. -/
theorem estimate_of_certificate {q : ℕ} (hq : 3 ≤ q)
    (hc : ∀ b : Grid, Nonempty (Certificate b q)) {C : ℝ}
    (hn : (4*R+2:ℕ) ≤ C) (hr : required q ≤ C) : Estimate C := by
  intro b d W T K Q hW hT hlen hB hK hQ hd
  have hs : Small q b T K Q :=
    ⟨hq,hB,hK,(mul_le_mul_of_nonneg_right hr (by linarith)).trans hQ⟩
  obtain ⟨c⟩ := hc b
  obtain ⟨G,hm,hp,hg⟩ := diagonalization hd hs c
  have hsize : 4*R+2 ≤ b.n := by exact_mod_cast hn.trans hlen
  exact ⟨G,hm,hp,fun ω hω _ h => (hg ω hω).insulating hW hs.B hsize h⟩

/-- One sufficient ratio of the two logarithmic scales. -/
theorem rotation_interval_explicit : Estimate ((10:ℝ)^24) :=
  estimate_of_certificate (q := 2200000) (by decide) (fun b => ⟨treeCertificate b⟩)
    (by norm_num [R]) (by norm_num [required,Success.budget,tariff,R])

/-- Uniform insulating interval estimate for the random-field Heisenberg chain. -/
theorem rotation_interval : ∃ C : ℝ, 1 ≤ C ∧ Estimate C :=
  ⟨(10:ℝ)^24,by norm_num,rotation_interval_explicit⟩

end Mbl.Heisenberg.Rotation

