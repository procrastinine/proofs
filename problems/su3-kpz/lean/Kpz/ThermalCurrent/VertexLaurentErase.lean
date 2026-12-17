import Kpz.ThermalCurrent.VertexLaurentProbe

/-!
# Erasing earlier rows at a fixed Casimir eigenvalue

This is a finite matrix estimate. The constants are uniform in the
number of earlier rows. The rapidity threshold may depend on the
requested relative degree and on the physical interval.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A L : Table α ι} {R S : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {T : Fin N → Family α} {V₀ : Fin N → Mat (Fin d)} {R₀ : Table β (Fin d)} {c₀ : I → ℂ}

variable {χ u v : ℝ} {t : I} {w : List (Index d)}

lemma crossed_scalar (M : Exchange α β) (X : Family (Pair α β)) :
    crossed M (Matrix.scalar ι X) = Matrix.scalar ι (M.act X) := by
  ext i j : 1
  change M.act (Matrix.scalar ι _ i j) = _
  simp only [Matrix.scalar_apply,diagonal_apply]
  split <;> simp

lemma covariance_of_rotations (T : Fin N → Family α) (Y : Fin N → Family β)
    (ht : ∀ a, dagger (T a) = T a) (hy : ∀ a, dagger (Y a) = Y a)
    (hd : ∀ a, (D a)ᴴ = D a)
    (hm : ∀ a, Commute M.U (left β (T a)+right α (Y a)))
    (hr : ∀ a, Commute R (jointSpin Y D a)) : Covariance M T D R := by
  have hh (a : Fin N) : star (jointSpin T D a) = jointSpin T D a := by
    rw [jointSpin,star_add,scalar_star,fixed_star,ht,hd]
  refine ⟨hh,fun a => ⟨Y a,?_⟩⟩
  let K := earlierTable β (jointSpin T D a) + Matrix.scalar ι (right α (Y a))
  have hk : star K = K := by
    unfold K
    rw [star_add,← earlier_star,hh,scalar_star,right_star,hy]
  have hc : Commute K (freshTable α R) := by
    have he : K = Matrix.scalar ι (left β (T a)) + freshTable α (jointSpin Y D a) := by
      unfold K jointSpin
      rw [map_add,map_add,earlier_scalar,earlier_fixed,fresh_scalar,fresh_fixed]
      abel
    rw [he]
    apply Commute.add_left _ ((hr a).symm.map (freshTable α))
    apply Matrix.ext
    intro i j
    rw [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,fresh_apply,(commute ..).eq]
  change crossed M K = K ∧ Commute K (freshTable α R) ∧ Commute K (star (freshTable α R))
  refine ⟨?_,hc,?_⟩
  · have he : K = Matrix.scalar ι (left β (T a)+right α (Y a)) + fixed (Pair α β) (D a) := by
      unfold K jointSpin
      rw [map_add,map_add,earlier_scalar,earlier_fixed]
      abel
    rw [he,map_add,crossed_scalar,crossed_fixed,Exchange.act_apply,(hm a).eq,
      mul_assoc,M.inverse,mul_one]
  · have hs := congrArg star hc.eq
    rw [star_mul,star_mul,hk] at hs
    exact hs.symm

def physicalLap (D : Fin N → Mat ι) (X : Mat ι) :=
  ∑ a, (D a * (D a * X - X * D a) - (D a * X - X * D a) * D a)

lemma lap_fixed (D : Fin N → Mat ι) (X : Mat ι) :
    totalLap T D (fixed α X) = fixed α (physicalLap D X) := by
  have ht (a : Fin N) (Y : Mat ι) :
      pulse T D a (fixed α Y) = fixed α (D a * Y - Y * D a) := by
    rw [pulse,jointSpin,add_mul,mul_add,scalar_fixed,add_sub_add_left_eq_sub,
      map_sub,map_mul,map_mul]
  simp only [totalLap,ht,physicalLap,map_sum]

theorem erase (hb : Moments B ε) (hp : Passage B M J T V₀ R₀ c₀)
    (hr : Sweep B M J D R c) (hc : Covariance M T D R) (hu : star R*R = 1)
    (χ : ℝ) (hcut : 0 < p) {g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : I), C * τ.value t ≤ g/4 →
      ‖1+J.μ t*(χ:ℂ)‖ ≤ 1 - g*τ.value t^2 →
      ∀ X : Mat ι, physicalLap D X = (χ:ℂ) • X → ∀ n : ℕ,
      normalizedHS (pack t ((advance M R ^ n) (fixed α X))) ≤
        coeffCost X * ((C+8*C/(g*τ.value t^2))^p *
          ((1-g*τ.value t^2/2)^n + ε.value t^p)) := by
  obtain ⟨C,hC,hU⟩ := controls_of_gap hb hp hr χ p hg
  refine ⟨C,hC,fun t hτ hgap X hX n => ?_⟩
  have hE : totalLap T D (fixed α X) = (χ:ℂ) • fixed α X := by rw [lap_fixed,hX,map_smul]
  exact probe_bound hc hu X hE hcut (fun φ => hU t φ hτ hgap n)

end Kpz.ThermalCurrent.Laurent
