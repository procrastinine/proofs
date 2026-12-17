import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# Half sums in the two classical signed coordinate systems

In each coordinate direction one axis root contributes its length
and every pair of positive roots with that leading coordinate adds
twice the coordinate scale. Indexing the roots by the first coordinate,
a possible second coordinate and a sign gives one calculation for
types B and C.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SignedRoots

variable {c : ℝ}

abbrev Index (n : ℕ) := Σ i : Fin n, Option ({j : Fin n // i < j} × Bool)

def weight (δ c : ℝ) : Index n → Fin n → ℝ
  | ⟨i,none⟩ => Pi.single i c
  | ⟨i,some (j,s)⟩ => Pi.single i δ + Pi.single j.val (if s then δ else -δ)

lemma single_neg (i : Fin n) (δ : ℝ) :
    (Pi.single i (-δ) : Fin n → ℝ) = -(Pi.single i δ : Fin n → ℝ) := by
  funext t
  simp only [Pi.single_apply,Pi.neg_apply]
  split <;> simp

private lemma leading (hd : 0 < δ) (hc : 0 < c) (u : Index n) :
    0 < weight δ c u u.1 := by
  rcases u with ⟨i,_|⟨j,s⟩⟩
  · simpa [weight] using hc
  simp [weight,j.property.ne,hd]

private lemma earlier (u : Index n) (i : Fin n) (h : i < u.1) :
    weight δ c u i = 0 := by
  rcases u with ⟨a,_|⟨j,s⟩⟩
  · simp [weight,h.ne]
  simp [weight,h.ne,(lt_trans h j.property).ne]

private lemma second (hd : 0 < δ) {i : Fin n}
    (u v : Option ({j : Fin n // i < j} × Bool))
    (he : weight δ c ⟨i,u⟩ = weight δ c ⟨i,v⟩) : u = v := by
  rcases u with _|⟨j,s⟩ <;> rcases v with _|⟨k,t⟩
  · rfl
  · have h := congrFun he k.val
    cases t <;> simp [weight,k.property.ne.symm] at h <;> linarith
  · have h := congrFun he j.val
    cases s <;> simp [weight,j.property.ne.symm] at h <;> linarith
  have h := congrFun he j.val
  have hk : j = k := by
    apply Subtype.ext
    by_contra hn
    cases s <;> simp [weight,j.property.ne.symm,hn] at h <;> linarith
  subst k
  cases s <;> cases t <;> first | rfl | simp [weight,j.property.ne.symm] at h; linarith

lemma injective (hd : 0 < δ) (hc : 0 < c) : Function.Injective (weight (n:=n) δ c) := by
  intro u v he
  have h : u.1 = v.1 := by
    rcases lt_trichotomy u.1 v.1 with h|h|h
    · exact (leading hd hc u).ne' ((congrFun he _).trans (earlier v _ h)) |>.elim
    · exact h
    exact (leading hd hc v).ne' ((congrFun he.symm _).trans (earlier u _ h)) |>.elim
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  dsimp at h
  subst j
  rw [second hd u v he]

lemma total (δ c : ℝ) (i : Fin n) :
    (∑ u : Index n, weight δ c u) i = c + 2*δ*((n:ℝ) - 1 - i.val) := by
  rw [Fintype.sum_sigma,Finset.sum_apply]
  have pair (a : Fin n) (b : {j : Fin n // a < j}) :
      (∑ s : Bool, weight δ c ⟨a,some (b,s)⟩ i) = 2 * (Pi.single a δ : Fin n → ℝ) i := by
    rw [Fintype.sum_bool,weight,weight,Pi.add_apply,Pi.add_apply]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    by_cases h : i = b.val
    · simp [h,two_mul]; ring
    simp [h,two_mul]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Finset.sum_apply,pair]
  rw [Finset.sum_eq_single i]
  · have h : Fintype.card {j : Fin n // i < j} = n - 1 - i.val := by
      rw [Fintype.card_subtype,show univ.filter (i < ·) = Ioi i by ext; simp,Fin.card_Ioi]
    rw [weight,Pi.single_eq_same,Finset.sum_const,card_univ,h,nsmul_eq_mul,Pi.single_eq_same,
      Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    ring
  · intro j _ hj
    simp [weight,hj.symm]
  simp

theorem half (H : RootFrame U ρ) (hd : 0 < δ) (hc : 0 < c)
    (hw : ∀ j, ∃ u, U.rootWeight j = weight δ c u)
    (hu : ∀ u, ∃ j, U.rootWeight j = weight δ c u) (i : Fin n) :
    ρ i = c/2 + δ*((n:ℝ)-1-i.val) := by
  choose f hf using hw
  have hb : Function.Bijective f := by
    refine ⟨fun a b he => H.distinct (by rw [hf,hf,he]),fun u => ?_⟩
    obtain ⟨j,hj⟩ := hu u
    exact ⟨j,injective hd hc ((hf j).symm.trans hj)⟩
  have he := congrFun (Fintype.sum_bijective f hb U.rootWeight (weight δ c) hf) i
  rw [H.half,Pi.smul_apply,smul_eq_mul,total] at he
  linarith

end SignedRoots
end Kpz.ThermalCurrent
