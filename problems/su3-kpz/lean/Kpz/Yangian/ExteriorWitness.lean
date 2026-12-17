import Kpz.Yangian.ExteriorPrimitive

/-!
# A nonzero coefficient after projection to primitive forms

Start from the same monomial on both sides using extra indices
beyond the two columns. Moving down the columns, add pᵢ on the
left in the first u rows, and qᵢ on the right in the doubled
rows and the final v single rows. The canonical relations show
directly that the coefficient never vanishes.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Fermions

variable {m n : ℕ} {F : Fermions m n} {k a b l p q r u v : ℕ} {X Y : One m}

namespace Primitive

lemma passD (hy : F.Primitive (k+1) q Y) (hk : k < n) (a l : ℕ) :
    ∃ z : ℂ, z ≠ 0 ∧
      F.D k * (F.product a (k+1) l * ((F.D k)ᴴ * Y)) = z • (F.product a (k+1) l * Y) := by
  obtain ⟨z,hz,he⟩ := F.transport (a:=a) (k:=k+1) (l:=l)
    (fun j _ _ => F.DC k j) (fun j _ _ => F.DD k j)
  exact ⟨z,hz,by rw [← mul_assoc, he, smul_mul_assoc, mul_assoc, hy.cancelD hk]⟩

lemma passB (hy : F.Primitive (k+1) q Y) (a l : ℕ) :
    F.B k * (F.product a (k+1) l * Y) = F.C k * (F.product a (k+1) l * Y) := by
  obtain ⟨z,_,he⟩ := F.transport (a:=a) (k:=k+1) (l:=l)
    (fun j _ _ => F.DC k j) (fun j _ _ => F.DD k j)
  rw [B, add_mul, ← mul_assoc (F.D k), he, smul_mul_assoc, mul_assoc, hy.noD, mul_zero,
    smul_zero, add_zero]

lemma doubled (hx : F.Primitive (k+1) p X) (hy : F.Primitive (k+1) q Y)
    (hk : k < n) (ha : k < a) (hn : Xᴴ * (F.product a (k+1) l * Y) ≠ 0) :
    (F.C k * X)ᴴ * (F.product a k (l+1) * ((F.D k)ᴴ * Y)) ≠ 0 := by
  obtain ⟨z,hz,he⟩ := hy.passD hk a l
  rw [product, factor, ite_eq_left ha, mul_assoc, mul_assoc, ← mul_assoc,
    hx.cancelC hk, he, mul_smul_comm]
  exact smul_ne_zero hz hn

lemma first_single (hx : F.Primitive (k+1) p X) (hy : F.Primitive (k+1) q Y)
    (hk : k < n) (ha : a ≤ k) (hn : Xᴴ * (F.product a (k+1) l * Y) ≠ 0) :
    (F.C k * X)ᴴ * (F.product a k (l+1) * Y) ≠ 0 := by
  rw [product, factor, ite_eq_right ha.not_gt, mul_assoc, hy.passB, ← mul_assoc,
    hx.cancelC hk]
  exact hn

lemma last_single (hx : F.Primitive (k+1) p X) (hy : F.Primitive (k+1) q Y)
    (hk : k < n) (ha : a ≤ k) (hn : Xᴴ * (F.product a (k+1) l * Y) ≠ 0) :
    Xᴴ * (F.product a k (l+1) * ((F.D k)ᴴ * Y)) ≠ 0 := by
  obtain ⟨z,hz,he⟩ := hy.passD hk a l
  rw [product, factor, ite_eq_right ha.not_gt, mul_assoc, B, add_mul, he,
    mul_add, ← mul_assoc, hx.noC, zero_mul, zero_add, mul_smul_comm]
  exact smul_ne_zero hz hn

end Primitive

theorem witness_tail (F : Fermions m n) (hab : a ≤ b) (hb : b ≤ k+l)
    (hle : k+l ≤ n) (hp : k+l+p ≤ n) :
    ∃ X Y, F.Primitive k (p + (b-k)) X ∧
      F.Primitive k (p + (a-k) + (k+l-max k b)) Y ∧ Xᴴ * (F.product a k l * Y) ≠ 0 := by
  induction l generalizing k with
  | zero =>
    obtain ⟨X,hx,hn⟩ := Primitive.exists_tail F k p (by omega)
    rw [show p+(b-k)=p by omega, show p+(a-k)+(k+0-max k b)=p by omega, product]
    exact ⟨X,X,hx,hx,by rw [one_mul]; exact hn⟩
  | succ l ih =>
    obtain ⟨X,Y,hx,hy,hn⟩ := ih (k:=k+1) (by omega) (by omega) (by omega)
    have hk : k < n := by omega
    rcases lt_or_ge k a with ha | ha
    · refine ⟨_,_,?_,?_,hx.doubled hy hk ha hn⟩
      · convert hx.p hk using 1
        omega
      · convert hy.q hk using 1
        omega
    rcases lt_or_ge k b with hkb | hkb
    · refine ⟨_,_,?_,?_,hx.first_single hy hk ha hn⟩
      · convert hx.p hk using 1
        omega
      · convert hy.skip using 1
        omega
    refine ⟨_,_,?_,?_,hx.last_single hy hk ha hn⟩
    · convert hx.skip using 1
      omega
    · convert hy.q hk using 1
      omega

/-- The two-column operator acts nontrivially on the primitive
degree-r subspace after projection. -/
theorem two_column_witness (F : Fermions m n) (hv : v ≤ u) (hu : u ≤ r) (hn : r+v ≤ n) :
    ∃ X Y, F.Primitive 0 r X ∧ F.Primitive 0 r Y ∧
      Xᴴ * (F.product (u-v) 0 (u+v) * Y) ≠ 0 := by
  have he := F.witness_tail (a:=u-v) (b:=u) (k:=0) (l:=u+v) (p:=r-u)
    (by omega) (by omega) (by omega) (by omega)
  rwa [show r-u+(u-0)=r by omega, show r-u+(u-v-0)+(0+(u+v)-max 0 u)=r by omega] at he

end Kpz.Yangian.Fermions
