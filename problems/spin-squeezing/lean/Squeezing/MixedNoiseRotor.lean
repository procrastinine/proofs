module

public import Squeezing.MixedNoiseMomentum

@[expose] public section

/-!
# The full kinetic square at a Gaussian return

We use $v(P+\lambda Q/\sqrt{r})^2/(2N)$ and a centered Gaussian
law of variance $sN$ for the independent momentum. Both the bare
return and the return with two independent sign arrays lead to a
noisy twisted product with the same noise strength $4sr/\lambda^2$.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed OAT
open scoped NNReal

variable {r n : ℕ} {i j : Fin r} {g : ℝ} {K : Op (n+2)}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : E →ₗᵢ[ℂ] FieldL2 r (n+2)} {G : Config (n+2) → E ≃ₗᵢ[ℂ] E}
  {U : E ≃ₗᵢ[ℂ] E} {ψ : E}

def rotor (Φ : Op (n+2) → Op (n+2)) (K : Op (n+2)) (r : ℕ) (s : ℝ≥0) (g v t : ℝ) :=
  momentum Φ K s (v/(2*particles n)) (g/Real.sqrt r) t

theorem Covariant.rotor {Φ : Op (n+2) → Op (n+2)} (h : Covariant Φ)
    (hz : Commute K (jz (n+2))) (s : ℝ≥0) (v t p : ℝ) (hr : 0 < r) (hg : g ≠ 0)
    (he : ∀ χ : ℝ, Φ (propagator (K + (χ:ℂ) • (jz (n+2))^2) t) =
      state (n+2) p (t*χ)) :
    rotor Φ K r s g v t =
      MixedNoise.sample n p (v*g^2*t/(2*r*particles n)) (4*(s:ℝ)*r/g^2) := by
  rw [MixedNoise.rotor,h.sample hz _ _ _ p (by positivity) (he _)]
  have hn := CubicTime.size_pos n
  have hs : 0 < (r:ℝ) := by positivity
  rw [div_pow,Real.sq_sqrt hs.le]
  congr 1 <;> field_simp

theorem spin (h : Return S G U ψ i j g) (hd : i ≠ j) (hg : g ≠ 0)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx (n+2))) (hz : Commute K (jz (n+2)))
    (s : ℝ≥0) (v t : ℝ) :
    rotor (fun V => partialTrace (dressed G U ψ V)) K r s g v t =
      sample n (Real.exp (-g^2/2)) (v*g^2*t/(2*r*particles n)) (4*(s:ℝ)*r/g^2) :=
  (dressed_covariant G U ψ).rotor hz s v t _ (Nat.zero_lt_of_lt i.isLt) hg
    (h.spin hd hK hx hz t)

theorem spin_signs (h : Return S G U ψ i j g) (hd : i ≠ j) (hg : g ≠ 0)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx (n+2))) (hz : Commute K (jz (n+2)))
    (s : ℝ≥0) (v t θ : ℝ) :
    rotor (fun V => withSigns (fun W => partialTrace (dressed G U ψ W)) V θ (-θ))
      K r s g v t =
      sample n (Real.exp (-g^2/2)*Real.cos θ^2)
        (v*g^2*t/(2*r*particles n)) (4*(s:ℝ)*r/g^2) :=
  ((dressed_covariant G U ψ).signs _ _).rotor hz s v t _ (Nat.zero_lt_of_lt i.isLt) hg
    (fun χ => h.signs hd hK hx hz t χ θ)

theorem spin_floor (h : Return S G U ψ i j g) (hd : i ≠ j) (hg : g ≠ 0)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx (n+2))) (hz : Commute K (jz (n+2)))
    (s : ℝ≥0) (v t q : ℝ)
    (hw : Witness (rotor (fun V => partialTrace (dressed G U ψ V)) K r s g v t) q) :
    (4*(s:ℝ)*r/g^2) / ((1+4*(s:ℝ)*r/g^2)*Real.exp (-g^2/2)^2) ≤ q := by
  rw [spin h hd hg hK hx hz] at hw
  exact sample_floor (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by nlinarith))
    (by positivity) hw

theorem signs_floor (h : Return S G U ψ i j g) (hd : i ≠ j) (hg : g ≠ 0)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx (n+2))) (hz : Commute K (jz (n+2)))
    (s : ℝ≥0) (v t θ q : ℝ) (hθ : Real.cos θ ≠ 0)
    (hw : Witness (rotor (fun V => withSigns (fun W => partialTrace (dressed G U ψ W))
      V θ (-θ)) K r s g v t) q) :
    (4*(s:ℝ)*r/g^2) / ((1+4*(s:ℝ)*r/g^2)*(Real.exp (-g^2/2)*Real.cos θ^2)^2) ≤ q := by
  rw [spin_signs h hd hg hK hx hz] at hw
  have hc : Real.cos θ ^ 2 ≤ 1 := by linarith only [Real.cos_sq' θ,sq_nonneg (Real.sin θ)]
  exact sample_floor (by positivity)
    ((mul_le_of_le_one_right (Real.exp_pos _).le hc).trans
      (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity) hw

end Squeezing.MixedNoise
