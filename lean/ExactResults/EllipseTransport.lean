module

public import ExactResults.EllipseCircle
public import ExactResults.EllipseShape

/-!
# Transport in one real direction

The analytic ingredient is strict decrease of E(k)K(k'). The only
transcendence input for the two normalized measurements is independence
of π/K and E/K at the reference modulus. A final argument applies to
families of arbitrary cardinality.
-/

@[expose] public section
noncomputable section
open Real Set
namespace ExactResults.EllipseTransport
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseBridge
open ExactResults.EllipseCircle
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations
open ExactResults.EllipseShape

/-- These equations encode only the two consequences of geometric
transport used below. The theorem does not infer them from an isogeny. -/
structure SameDirection (F : Subfield ℝ) (k l : ℝ) where
  β : F
  δ : F
  second : E l = (β:ℝ) * E k + (δ:ℝ) * K k
  first : K (√(1-k^2)) = (β:ℝ) * K (√(1-l^2))

variable {F : Subfield ℝ} {k l : ℝ}

/-- The coefficient δ measures the discrepancy of the two shape values. -/
theorem SameDirection.difference (t : SameDirection F k l) :
    shapeF l - shapeF k = (t.δ:ℝ) * K k * K (√(1-l^2)) := by
  unfold shapeF
  rw [t.second, t.first]
  ring

theorem SameDirection.separation (t : SameDirection F k l)
    (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l) :
    t.δ ≠ 0 := by
  intro hz
  have he := t.difference
  rw [hz] at he
  simp only [Subfield.coe_zero, zero_mul, sub_eq_zero] at he
  exact hne (shapeF_strict.injOn hk hl he.symm)

/-- The independence hypothesis is classical in form and is weaker than
independence of all four periods. -/
theorem SameDirection.ratios (t : SameDirection F k l)
    (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l)
    (h : AlgebraicIndependent F ![π / K k, E k / K k]) :
    AlgebraicIndependent F ![E k / π, E l / π] := by
  have hd : 0 * t.β - 1 * t.δ ≠ 0 := by simpa using t.separation hk hl hne
  have hw := ratio_rows h 0 1 t.δ t.β hd
  rw [t.second, add_comm]
  simpa only [map_zero, map_one, zero_mul, one_mul, zero_add] using! hw

theorem SameDirection.length_ratios (t : SameDirection F k l)
    (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l)
    (h : AlgebraicIndependent F ![π / K k, E k / K k])
    {a b d e : ℝ} (ha : 0 < a) (hd : 0 < d) (haF : a ∈ F) (hdF : d ∈ F)
    (hm : b^2 = a^2 * (1-k^2)) (hn : e^2 = d^2 * (1-l^2)) :
    AlgebraicIndependent F ![perimeter a b / π, perimeter d e / π] := by
  let A : F := ⟨4*a, F.mul_mem (ofNat_mem F 4) haF⟩
  let B : F := ⟨4*d, F.mul_mem (ofNat_mem F 4) hdF⟩
  have ha' : A ≠ 0 := by
    intro he
    have : 4*a = (0:ℝ) := congrArg Subtype.val he
    linarith
  have hb' : B ≠ 0 := by
    intro he
    have : 4*d = (0:ℝ) := congrArg Subtype.val he
    linarith
  rw [perimeter_eq ha hm, perimeter_eq hd hn, mul_div_assoc, mul_div_assoc (4*d)]
  have hscale := scale_pair (t.ratios hk hl hne h) ha' hb'
  exact hscale

/-- If two independent numbers were both algebraic over the same
singly generated algebra, one could recover them from a repeated tuple. -/
theorem normalized_alternative {R L : Type*} [Field R] [Field L] [Algebra R L]
    {p x y : L} (hp : Transcendental R p)
    (h : AlgebraicIndependent R ![x/p, y/p]) :
    AlgebraicIndependent R ![p,x] ∨ AlgebraicIndependent R ![p,y] := by
  let S := Algebra.adjoin R (range ![p,p])
  have ap : IsAlgebraic S p := coordinate_alg R ![p,p] 0
  have aux (z : L) (hz : ¬ AlgebraicIndependent R ![p,z]) : IsAlgebraic S (z/p) := by
    have hpi : AlgebraicIndependent R (fun j : {j : Fin 2 // j ≠ 1} => ![p,z] j) := by
      have : Subsingleton {j : Fin 2 // j ≠ 1} := ⟨by decide⟩
      rw [algebraicIndependent_singleton_iff ⟨0,by decide⟩]
      exact hp
    have hs : ![p,z] '' ({1}ᶜ : Set (Fin 2)) = range ![p,p] := by
      ext u
      constructor
      · rintro ⟨i,hi,rfl⟩
        fin_cases i
        · exact ⟨0,rfl⟩
        · exact (hi rfl).elim
      · rintro ⟨i,rfl⟩
        fin_cases i <;> exact ⟨0,by decide,rfl⟩
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1, hs,
      and_iff_right hpi, not_transcendental_iff] at hz
    rw [div_eq_mul_inv]
    exact hz.mul ap.inv
  by_contra! hbad
  have hi : AlgebraicIndependent R ![p,p] := by
    apply independent_of_recovery h
    intro i
    fin_cases i
    · exact aux x hbad.1
    · exact aux y hbad.2
  exact (show (0 : Fin 2) ≠ 1 by decide) (hi.injective rfl)

theorem SameDirection.alternative (t : SameDirection F k l)
    (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l)
    (hp : Transcendental F π) (h : AlgebraicIndependent F ![π / K k, E k / K k]) :
    AlgebraicIndependent F ![π, E k] ∨ AlgebraicIndependent F ![π, E l] :=
  normalized_alternative hp (t.ratios hk hl hne h)

theorem SameDirection.length_alternative (t : SameDirection F k l)
    (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l)
    (hp : Transcendental F π) (h : AlgebraicIndependent F ![π / K k, E k / K k])
    {a b d e : ℝ} (ha : 0 < a) (hd : 0 < d) (haF : a ∈ F) (hdF : d ∈ F)
    (hm : b^2 = a^2 * (1-k^2)) (hn : e^2 = d^2 * (1-l^2)) :
    AlgebraicIndependent F ![π,perimeter a b] ∨ AlgebraicIndependent F ![π,perimeter d e] :=
  normalized_alternative hp (t.length_ratios hk hl hne h ha hd haF hdF hm hn)

abbrev realAlgebraics := (algebraicClosure ℚ ℝ).toSubfield

theorem pi_over_realAlgebraics : Transcendental realAlgebraics π := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact (transcendental_pi.extendScalars ℚ).algebraicClosure

/-- There is at most one exceptional modulus in an arbitrary family
with pairwise real transport. No independence across isogeny classes
or four-period result is assumed. -/
theorem at_most_one_exception (s : Set ℝ) (hs : s ⊆ Ioo (0:ℝ) 1)
    (ht : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Nonempty (SameDirection realAlgebraics k l))
    (hi : ∀ k ∈ s, AlgebraicIndependent realAlgebraics ![π / K k, E k / K k]) :
    Set.Subsingleton {k ∈ s | ¬ AlgebraicIndependent realAlgebraics ![π,E k]} := by
  rintro k ⟨hk,hk'⟩ l ⟨hl,hl'⟩
  by_contra hne
  obtain ⟨t⟩ := ht k hk l hl hne
  exact (t.alternative (hs hk) (hs hl) hne pi_over_realAlgebraics (hi k hk)).elim hk' hl'

/-- Even when several axis scalings are admitted at every modulus, the
set of moduli with at least one exceptional perimeter is a subsingleton. -/
theorem at_most_one_exceptional_shape (s : Set ℝ) (hs : s ⊆ Ioo (0:ℝ) 1)
    (ht : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Nonempty (SameDirection realAlgebraics k l))
    (hi : ∀ k ∈ s, AlgebraicIndependent realAlgebraics ![π / K k, E k / K k]) :
    Set.Subsingleton {k ∈ s | ∃ a b : ℝ, 0 < a ∧ a ∈ realAlgebraics ∧
      b^2 = a^2*(1-k^2) ∧ ¬ AlgebraicIndependent realAlgebraics ![π,perimeter a b]} := by
  rintro k ⟨hk,a,b,ha,haF,hm,hk'⟩ l ⟨hl,d,e,hd,hdF,hn,hl'⟩
  by_contra hne
  obtain ⟨t⟩ := ht k hk l hl hne
  exact (t.length_alternative (hs hk) (hs hl) hne pi_over_realAlgebraics
    (hi k hk) ha hd haF hdF hm hn).elim hk' hl'

section Reference
variable {r : ℝ}

/-- Transporting every measurement to the same reference avoids imposing
a separate transcendence hypothesis at each member of the family. -/
theorem SameDirection.row_determinant (t : SameDirection F r k) (u : SameDirection F r l)
    (hr : r ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1)
    (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l) :
    t.δ * u.β - t.β * u.δ ≠ 0 := by
  intro hz
  have h : (t.δ:ℝ) * u.β - (t.β:ℝ) * u.δ = 0 := congrArg Subtype.val hz
  have hp : 0 < K (√(1-r^2)) := by
    have h₀ : 0 < √(1-r^2) := sqrt_pos.mpr (by nlinarith [hr.1,hr.2])
    have h₁ : √(1-r^2) < 1 := by
      rw [sqrt_lt' (by norm_num)]
      nlinarith [sq_pos_of_pos hr.1]
    exact pi_div_two_pos.trans (shape_K_gt_half_pi h₀ h₁)
  have he : shapeF k * K (√(1-r^2)) = shapeF l * K (√(1-r^2)) := by
    calc
      _ = shapeF k * ((u.β:ℝ) * K (√(1-l^2))) := by rw [u.first]
      _ = shapeF l * ((t.β:ℝ) * K (√(1-k^2))) := by
        unfold shapeF
        rw [t.second,u.second]
        linear_combination K r * K (√(1-k^2)) * K (√(1-l^2)) * h
      _ = _ := by rw [t.first]
  exact hne (shapeF_strict.injOn hk hl (mul_right_cancel₀ hp.ne' he))

theorem SameDirection.ratios_from_reference (t : SameDirection F r k) (u : SameDirection F r l)
    (hr : r ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1)
    (hl : l ∈ Ioo (0:ℝ) 1) (hne : k ≠ l)
    (h : AlgebraicIndependent F ![π / K r, E r / K r]) :
    AlgebraicIndependent F ![E k / π, E l / π] := by
  have hw := ratio_rows h t.δ t.β u.δ u.β (t.row_determinant u hr hk hl hne)
  rw [t.second, u.second, add_comm ((t.β:ℝ) * E r), add_comm ((u.β:ℝ) * E r)]
  exact hw

theorem at_most_one_from_reference (s : Set ℝ) (hs : s ⊆ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : ∀ k ∈ s, Nonempty (SameDirection realAlgebraics r k))
    (h : AlgebraicIndependent realAlgebraics ![π / K r, E r / K r]) :
    Set.Subsingleton {k ∈ s | ¬ AlgebraicIndependent realAlgebraics ![π, E k]} := by
  rintro k ⟨hk,hk'⟩ l ⟨hl,hl'⟩
  by_contra hne
  obtain ⟨t⟩ := ht k hk
  obtain ⟨u⟩ := ht l hl
  have hi := t.ratios_from_reference u hr (hs hk) (hs hl) hne h
  exact (normalized_alternative pi_over_realAlgebraics hi).elim hk' hl'

/-- A single reference input suffices even for the exceptional set in
the original problem, measured by the field of the length and area. -/
theorem at_most_one_measured_from_reference (s : Set ℝ) (hs : s ⊆ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : ∀ k ∈ s, Nonempty (SameDirection realAlgebraics r k))
    (h : AlgebraicIndependent realAlgebraics ![π / K r, E r / K r]) :
    Set.Subsingleton {k ∈ s | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      a ∈ realAlgebraics ∧ b ∈ realAlgebraics ∧ b^2 = a^2*(1-k^2) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (range ![perimeter a b, orientedArea a b])) ≠ 2} := by
  apply (at_most_one_from_reference s hs hr ht h).anti
  rintro k ⟨hk,a,b,ha,hb,haF,hbF,hm,hn⟩
  refine ⟨hk,fun hki => hn ?_⟩
  let A : realAlgebraics := ⟨4 * a, realAlgebraics.mul_mem (ofNat_mem _ 4) haF⟩
  let B : realAlgebraics := ⟨a * b, realAlgebraics.mul_mem haF hbF⟩
  have ha' : A ≠ 0 := by
    intro he
    have : 4*a = (0:ℝ) := congrArg Subtype.val he
    linarith
  have hb' : B ≠ 0 := by
    intro he
    have : a*b = (0:ℝ) := congrArg Subtype.val he
    exact (mul_pos ha hb).ne' this
  rw [perimeter_eq ha hm, area_eq, show π*a*b = a*b*π by ring]
  have hi := scale_pair (swap_pair hki) ha' hb'
  exact rational_pair_trdeg hi

end Reference
end ExactResults.EllipseTransport
end
