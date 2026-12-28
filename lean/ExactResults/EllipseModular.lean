module

public import ExactResults.EllipseAlgebra

/-!
# From the modular values to measured triples

The analytic independence input and the evaluations of the derivatives
are explicit premises. All statements below concern field operations.
-/

@[expose] public section
noncomputable section

namespace ExactResults.EllipseModular
open ExactResults.EllipseAlgebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {I U V : Type}
local notation "φ" => algebraMap F E

/-- The finite projection of the sum-indexed analytic independence statement. -/
theorem modular_projection {p : E} {logs : U → E} {odd : V → E} {t a b : I → E}
    (h : AlgebraicIndependent F
      (Sum.elim (Sum.elim (Sum.elim (fun _ : Unit => p) logs) odd)
        (fun ik : I × Fin 3 => ![t ik.1, a ik.1, b ik.1] ik.2))) :
    AlgebraicIndependent F (productTuple p t a b (fun _ : Empty => 0)) := by
  let f : ProductIndex I Empty → ((Unit ⊕ U) ⊕ V) ⊕ (I × Fin 3)
    | none => .inl (.inl (.inl ()))
    | some (.inl ik) => .inr ik
    | some (.inr j) => nomatch j
  have hf : Function.Injective f := by
    rintro (_ | (ik | j)) (_ | (ik' | j')) <;> first | contradiction | simp [f]
  have he : productTuple p t a b (fun _ : Empty => 0) =
      (Sum.elim (Sum.elim (Sum.elim (fun _ : Unit => p) logs) odd)
        (fun ik : I × Fin 3 => ![t ik.1, a ik.1, b ik.1] ik.2)) ∘ f := by
    funext s
    rcases s with _ | (ik | j)
    · rfl
    · rfl
    · cases j
  rw [he]
  exact h.comp f hf

variable [Finite I]

/-- Write x=K, u=E, y=K complementary, and p=π. The four coefficient
families absorb the algebraic parameter, i, and derivatives of the rational J. -/
theorem modular_to_periods {p : E} {t a b x u y : I → E}
    (h : AlgebraicIndependent F (productTuple p t a b (fun _ : Empty => 0)))
    (c d e g : I → F)
    (ht : ∀ i, t i = φ (c i) * y i / x i)
    (ha : ∀ i, a i = φ (d i) * x i ^ 2 / p)
    (hb : ∀ i, b i = x i ^ 2 * (φ (e i) * x i ^ 2 + φ (g i) * x i * u i) / p ^ 2) :
    AlgebraicIndependent F (productTuple p x u y (fun _ : Empty => 0)) := by
  let w := productTuple p x u y (fun _ : Empty => 0)
  let R := Algebra.adjoin F (Set.range w)
  have ac : ∀ v : F, IsAlgebraic R (φ v) := coefficient_alg _
  have ap : IsAlgebraic R p := coordinate_alg F w none
  apply independent_of_recovery h
  rintro (_ | (⟨i,k⟩ | j))
  · exact ap
  · have ax : IsAlgebraic R (x i) := coordinate_alg F w (some (.inl (i, 0)))
    have au : IsAlgebraic R (u i) := coordinate_alg F w (some (.inl (i, 1)))
    have ay : IsAlgebraic R (y i) := coordinate_alg F w (some (.inl (i, 2)))
    have ax2 := ax.mul ax
    fin_cases k
    · change IsAlgebraic R (t i)
      rw [ht, div_eq_mul_inv]
      exact ((ac _).mul ay).mul ax.inv
    · change IsAlgebraic R (a i)
      rw [ha, div_eq_mul_inv, pow_two]
      exact ((ac _).mul ax2).mul ap.inv
    · change IsAlgebraic R (b i)
      simp only [hb, div_eq_mul_inv, pow_two]
      exact (ax2.mul (((ac _).mul ax2).add (((ac _).mul ax).mul au))).mul (ap.mul ap).inv
  · cases j

/-- A single complete block can replace the common coordinate by its fourth
measurement. The other triples may belong to arbitrarily many classes. -/
theorem replace_common_period {p D : E} {A B C : I → E}
    (h : AlgebraicIndependent F (productTuple p A B C (fun _ : Empty => 0)))
    (i : I) (a b c d : F)
    (hq : p = φ a * A i * C i - φ b * B i * C i + φ c * B i * D - φ d * A i * D) :
    AlgebraicIndependent F (productTuple D A B C (fun _ : Empty => 0)) := by
  let w := productTuple D A B C (fun _ : Empty => 0)
  let R := Algebra.adjoin F (Set.range w)
  have ac : ∀ v : F, IsAlgebraic R (φ v) := coefficient_alg _
  have aA : IsAlgebraic R (A i) := coordinate_alg F w (some (.inl (i, 0)))
  have aB : IsAlgebraic R (B i) := coordinate_alg F w (some (.inl (i, 1)))
  have aC : IsAlgebraic R (C i) := coordinate_alg F w (some (.inl (i, 2)))
  have aD : IsAlgebraic R D := coordinate_alg F w none
  apply independent_of_recovery h
  rintro (_ | (ik | j))
  · change IsAlgebraic R p
    rw [hq]
    exact (((((ac a).mul aA).mul aC).sub (((ac b).mul aB).mul aC)).add
      (((ac c).mul aB).mul aD)).sub (((ac d).mul aA).mul aD)
  · exact coordinate_alg F w (some (.inl ik))
  · cases j

/-- Combined modular input to one complete block and three positions per
remaining class. The determinant coordinate uses u=2E and v=2(K'-E'). -/
theorem modular_full_and_triples {p D : E} {logs : U → E} {odd : V → E}
    {t a b x u y v : I → E}
    (h : AlgebraicIndependent F
      (Sum.elim (Sum.elim (Sum.elim (fun _ : Unit => p) logs) odd)
        (fun ik : I × Fin 3 => ![t ik.1, a ik.1, b ik.1] ik.2)))
    (c d e g : I → F)
    (ht : ∀ i, t i = φ (c i) * y i / x i)
    (ha : ∀ i, a i = φ (d i) * x i ^ 2 / p)
    (hb : ∀ i, b i = x i ^ 2 * (φ (e i) * x i ^ 2 + φ (g i) * x i * u i) / p ^ 2)
    (det : ∀ i, y i * u i - x i * v i = p)
    (r s l m n o : I → F)
    (hd : ∀ i, r i * m i - s i * l i ≠ 0) (ho : ∀ i, o i ≠ 0)
    (i : I) (w₁ w₂ w₃ w₄ : F) :
    let A := fun j => φ (r j) * x j + φ (s j) * u j
    let B := fun j => φ (l j) * x j + φ (m j) * u j
    let C := fun j => φ (n j) * y j + φ (o j) * v j
    p = φ w₁ * A i * C i - φ w₂ * B i * C i + φ w₃ * B i * D - φ w₄ * A i * D →
    AlgebraicIndependent F (productTuple D A B C (fun _ : Empty => 0)) := by
  intro A B C hq
  have hp := modular_to_periods (modular_projection h) c d e g ht ha hb
  have hi := product_independent_finite hp det r s l m n o
    (fun _ => 0) (fun _ => 0) hd ho (fun j => nomatch j)
  have hz : (fun j : Empty => φ (0 : F) * (0 : E) + φ (0 : F) * p / (0 : E)) =
      (fun _ : Empty => (0 : E)) := by funext j; cases j
  rw [hz] at hi
  exact replace_common_period hi i w₁ w₂ w₃ w₄ hq

end ExactResults.EllipseModular
end
