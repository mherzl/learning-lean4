

open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r :=
  (λ (hxr : ∃ x : α, r) => Exists.elim hxr
    (λ (hx : α) (hr : r) => hr
    )
  )

example (a : α) : r → (∃ x : α, r) :=
  (λ (hr : r) => Exists.intro a hr
  )

example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := Iff.intro
  (λ (hxpxr : ∃ x, p x ∧ r) => Exists.elim hxpxr
    (λ hx hpxr => And.elim
      (λ hpx (hr : r) => And.intro
        (Exists.intro hx hpx)
        hr
      ) hpxr
    )
  )
  (λ (hxpxr : (∃ x, p x) ∧ r) => And.elim
    (λ (hxpx : ∃ x, p x) (hr : r) => Exists.elim hxpx
      (λ hx hpx => Exists.intro hx (And.intro hpx hr)
      )
    ) hxpxr
  )

#check And.intro

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := sorry

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := sorry
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := sorry
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry

