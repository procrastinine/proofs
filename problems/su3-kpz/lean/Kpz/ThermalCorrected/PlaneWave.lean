import Kpz.ThermalCorrected.RowProbe
import Kpz.ThermalCorrected.PairControl

/-!
# Fourier waves of measured bonds

For a Hermitian density, the adjoint of a finite wave changes the
sign of momentum. The two signs give the anticommutator correlation
without any reflection hypothesis on the Hamiltonian.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def plane (k : ℝ) (N : ℕ) (J : ℕ → M ι) :=
  ∑ i ∈ range N, ph k i • J i

omit [Fintype ι] [DecidableEq ι] in
lemma plane_adjoint (J : ℕ → M ι) (hj : ∀ i, (J i)ᴴ = J i) (k : ℝ) (N : ℕ) :
    (plane k N J)ᴴ = plane (-k) N J := by
  rw [plane,plane,conjTranspose_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_smul,hj,Complex.star_def,← ph_neg]
  simp [ph]

lemma plane_evo (H : M ι) (J : ℕ → M ι) (k t : ℝ) (N : ℕ) :
    evo H t (plane k N J) = plane k N (fun i => evo H t (J i)) := by
  simp only [plane,evo,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

lemma plane_pair (H K : M ι) (J : ℕ → M ι) (hj : ∀ i, (J i)ᴴ = J i)
    (k t β : ℝ) (N : ℕ) :
    gibbs K β ((plane k N J)ᴴ * evo H t (plane k N J)) =
      ∑ i ∈ range N, ∑ j ∈ range N, ph k ((j:ℤ)-i) * gibbs K β (J i * evo H t (J j)) := by
  rw [plane_evo,plane,plane,conjTranspose_sum,Finset.sum_mul,gibbs_sum]
  simp only [Finset.mul_sum,conjTranspose_smul,hj,smul_mul_assoc,mul_smul_comm,
    gibbs_sum,gibbs_smul,Complex.star_def,← ph_neg,← mul_assoc,← ph_add,sub_eq_add_neg]

/-- The correlation of a plane wave with its evolution is close to a double sum over the positions if the correlations of
the single terms are close to a function of the distance. The energy `H` generates the evolution and `K` is the exponent of the state. -/
theorem plane_lags (H K : M ι) {J : ℕ → M ι} (hj : ∀ i, (J i)ᴴ = J i) (hN : 0 < N) (k t β : ℝ) (F : ℤ → ℂ)
    (h : ∀ a < N, ∀ b < N, ‖gibbs K β (J a * evo H t (J b)) - F ((b:ℤ)-a)‖ ≤ C) :
    ‖gibbs K β ((plane k N J)ᴴ * evo H t (plane k N J)) / N -
      (∑ a ∈ range N, ∑ b ∈ range N, ph k ((b:ℤ)-a) * F ((b:ℤ)-a)) / N‖ ≤ N*C := by
  rw [plane_pair _ _ _ hj,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => N*C) ?_).trans_eq (by simp; ring)
  intro a ha
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => C) ?_).trans_eq (by simp)
  intro b hb
  rw [← mul_sub,norm_mul,norm_ph,one_mul]
  exact h a (mem_range.mp ha) b (mem_range.mp hb)

/-- The sum of the two errors of a plane wave of length `N`. -/
theorem control_sum {C' ρ' : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') :
    N*(C*ρ^r)+C'*((r:ℝ)^2/N+ρ'^r) ≤ (C+C')*((r:ℝ)^2/N+N*(max ρ ρ')^r) := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [add_mul C C']
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by gcongr; exact le_max_left ..)
      (le_add_of_nonneg_left (by positivity))) hC
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_trans (pow_le_pow_left₀ hρ' (le_max_right _ _) _)
        (le_mul_of_one_le_left (by positivity) hh))) hC'

def indexOp (α : Type) [Fintype α] [DecidableEq α] (J : Two d)
    (i : ℕ → Fin (edges n)) (a : ℕ) :=
  siteHom α _ (place (i a) J)

omit [Nonempty α] in
lemma index_star (J : Two d) (hj : Jᴴ = J) (i : ℕ → Fin (edges n)) (a : ℕ) :
    (indexOp α J i a)ᴴ = indexOp α J i a := by
  rw [indexOp,conjTranspose_siteHom,place_star,hj]

def packetTrace (η : Bond d) (X : Joint α d (edges n+1)) (J : Two d)
    (i : ℕ → Fin (edges n)) (N : ℕ) (k t β : ℝ) :=
  let H := free η α (edges n)+X
  let W := plane k N (indexOp α J i)
  gibbs H β (Wᴴ * evo H t W) / N

/-- The map of positions has unit increments and stays away from
both ends over the wave. Outside that interval it is immaterial. -/
structure CentralBlock (i : ℕ → Fin (edges n)) (N r : ℕ) : Prop where
  inside : ∀ a < N, Inside n r (i a)
  step : ∀ a < N, (i a).val = (i 0).val + a

omit [Nonempty α] in
theorem packet_lags {i : ℕ → Fin (edges n)} (hi : CentralBlock i N r) (hN : 0 < N)
    (G : GibbsLimit η β) (X : Joint α d (edges n+1)) (J : Two d) (hj : Jᴴ = J)
    (k t : ℝ) (h : ∀ a b : Fin (edges n), Inside n r a → Inside n r b →
      ‖endPair η X β t J a b - G.bondPair J J t ((b.val:ℤ)-a.val)‖ ≤ C) :
    ‖packetTrace η X J i N k t β -
      (∑ a ∈ range N, ∑ b ∈ range N, lag G J k t ((b:ℤ)-a)) / N‖ ≤ N*C := by
  refine plane_lags (free η α (edges n)+X) (free η α (edges n)+X) (index_star J hj i) hN k t β (fun x => G.bondPair J J t x) fun a ha b hb => ?_
  have he : (b:ℤ)-a = ((i b).val:ℤ)-(i a).val := by
    rw [hi.step b hb,hi.step a ha]
    omega
  simp only [he]
  exact h _ _ (hi.inside _ ha) (hi.inside _ hb)

theorem packet_control (G : GibbsLimit η β) (J : Two d) (hj : Jᴴ = J)
    (hz : Neutral η β J) (B : ℝ) :
    ∃ S C ρ : ℝ, 0 < S ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {r n N : ℕ} {b : Bool} {X : Joint α d (edges n+1)} {i : ℕ → Fin (edges n)},
      Perturbation (endSite b (edges n)) X B → CentralBlock i N r → 0 < N → 1 ≤ r →
      ∀ k t : ℝ, 0 ≤ t → S*t ≤ r →
      ‖packetTrace η X J i N k t β -
        G.equilibrium.phi (G.form.embed (bondDensity J)) (G.form.embed (bondDensity J)) k t‖ ≤
        C*((r:ℝ)^2/N+N*ρ^r) := by
  obtain ⟨S,C,ρ,hs,hc,hr,hr',hp⟩ := end_control G J hj hz B
  obtain ⟨S',C',ρ',hs',hc',hr₀,hr₁,hf⟩ := lag_control G J hj
  refine ⟨max S S',C+C',max ρ ρ',hs.trans_le (le_max_left ..),by positivity,
    hr.trans_le (le_max_left ..),max_lt hr' hr₁,?_⟩
  intro α _ _ _ r n N b X i hx hi hn hu k t ht h
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left S S') ht).trans h
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right S S') ht).trans h
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (packet_lags hi hn G X J hj k t (fun a b ha hb => hp hx ha hb t ht h₁))
      (hf r N hu hn k t ht h₂)).trans (control_sum hn hc.le hc'.le hr.le hr₀.le))

end Kpz.ThermalTransport.FiniteRow
