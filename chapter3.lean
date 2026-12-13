

variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p := Iff.intro
  (fun (hpq : p /\ q) => And.intro (And.right hpq) (And.left hpq))
  (fun (hqp : q /\ p) => And.intro (And.right hqp) (And.left hqp))

example : p ∨ q ↔ q ∨ p := Iff.intro
  (fun (hpq : p ∨ q) => Or.elim hpq
    (fun (hp:p) => Or.intro_right q hp)
    (fun (hq:q) => Or.intro_left p hq)
  )
  (fun (hqp : q ∨ p) => Or.elim hqp
    (fun (hq:q) => Or.intro_right p hq)
    (fun (hp:p) => Or.intro_left q hp)
  )

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := Iff.intro
  ( fun (hpqr : (p ∧ q) ∧ r) => 
    And.intro (hpqr.left.left) (And.intro hpqr.left.right hpqr.right)
  )
  ( fun (hpqr : p ∧ (q ∧ r)) => 
    And.intro (And.intro (hpqr.left) (hpqr.right.left)) (hpqr.right.right)
  )

#check Or.elim
#check Or.intro_right
#check Or.intro_left

example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := Iff.intro
  ( fun (hpqr : (p ∨ q) ∨ r) =>
    Or.elim hpqr
    (fun (hpq : p ∨ q) =>
      Or.elim hpq
      (fun (hp:p) => Or.intro_left (q ∨ r) hp)
      (fun (hq:q) => Or.intro_right p (Or.intro_left r hq))
    )
    (fun (hr : r) => Or.intro_right p (Or.intro_right q hr))
  )
  ( fun (hpqr : p ∨ (q ∨ r)) => 
    Or.elim hpqr
    (fun (hp:p) => Or.intro_left r (Or.intro_left q hp))
    (fun (hqr:q ∨ r) => Or.elim hqr
      (fun (hq:q) => Or.intro_left r (Or.intro_right p hq))
      (fun (hr:r) => Or.intro_right (p ∨ q) hr)
    )
  )

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := sorry
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := sorry

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) := sorry
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := sorry
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := sorry
example : ¬p ∨ ¬q → ¬(p ∧ q) := sorry
example : ¬(p ∧ ¬p) := sorry
example : p ∧ ¬q → ¬(p → q) := sorry
example : ¬p → (p → q) := sorry
example : (¬p ∨ q) → (p → q) := sorry
example : p ∨ False ↔ p := sorry
example : p ∧ False ↔ False := sorry
example : (p → q) → (¬q → ¬p) := sorry

