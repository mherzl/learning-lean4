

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

example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := Iff.intro
  (fun (hpqr:p ∧ (q ∨ r)) => And.elim
    (fun (hp:p) (hqr:q∨r) => Or.elim hqr
      (fun (hq:q) => Or.intro_left (p ∧ r) (And.intro hp hq))
      (fun (hr:r) => Or.intro_right (p ∧ q) (And.intro hp hr))
    )
    hpqr
  )
  (fun (hpqpr:(p ∧ q) ∨ (p ∧ r)) => Or.elim hpqpr
    (fun (hpq:p ∧ q) => And.elim
      (fun (hp:p) (hq:q) => And.intro hp (Or.intro_left r hq))
      hpq
    )
    (fun (hpr:p ∧ r) => And.elim
      (fun (hp:p) (hr:r) => And.intro hp (Or.intro_right q hr))
      hpr
    )
  )

example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := Iff.intro
  (λ (hpqr : p ∨ (q ∧ r) ) => Or.elim hpqr
    (λ (hp : p) => And.intro
      (Or.intro_left q hp)
      (Or.intro_left r hp)
    )
    (λ (hqr : q ∧ r) => And.elim 
      (λ (hq : q) (hr : r) => And.intro
        (Or.intro_right p hq)
        (Or.intro_right p hr)
      )
      hqr
    )
  )
  (λ (hpqpr : (p ∨ q) ∧ (p ∨ r) ) => And.elim
    (λ (hpq : p ∨ q) (hpr : p ∨ r) => Or.elim hpq
      (λ (hp : p) => Or.intro_left (q ∧ r) hp)
      (λ (hq : q) => Or.elim hpr
        (λ (hp : p) => Or.intro_left (q ∧ r) hp)
        (λ (hr : r) => Or.intro_right p (And.intro hq hr))
      )
    )
    hpqpr
  )

-- other properties

example : (p → (q → r)) ↔ (p ∧ q → r) := Iff.intro
  (λ (hpqr : p → (q → r)) =>
    (λ (hpq : p ∧ q) => And.elim
      (λ (hp : p) (hq : q) => hpqr hp hq
      ) hpq
    )
  )
  (λ (hpqr : p ∧ q → r) =>
    (λ (hp : p) =>
      (λ (hq : q) => hpqr (And.intro hp hq)
      )
    )
  )

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := Iff.intro
  (λ (hpqr : (p ∨ q) → r) => And.intro
    (λ (hp : p) => hpqr (Or.intro_left q hp))
    (λ (hq : q) => hpqr (Or.intro_right p hq))
  )
  (λ (hprqr : (p → r) ∧ (q → r)) =>
    (λ (hpq : p ∨ q) => Or.elim hpq
      (λ (hp : p) => And.elim
        (λ (hpr : p → r) _ => hpr hp
        ) hprqr
      )
      (λ (hq : q) => And.elim
        (λ _ (hqr : q → r) => hqr hq
        ) hprqr
      )
    )
  )

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := Iff.intro
  (λ (hnpq : ¬(p ∨ q)) => And.intro
    (λ (hp : p) => hnpq (Or.intro_left q hp))
    (λ (hq : q) => hnpq (Or.intro_right p hq))
  )
  (λ (hnpnq : ¬p ∧ ¬q) =>
    (λ (hpq : p ∨ q) => And.elim
      (λ (hnp : ¬p) (hnq : ¬q) => Or.elim hpq
        (λ (hp : p) => hnp hp)
        (λ (hq : q) => hnq hq)
      ) hnpnq
    )
  )

example : ¬p ∨ ¬q → ¬(p ∧ q) :=
  (λ (hnpnq : ¬p ∨ ¬q) =>
    (λ (hpq : p ∧ q) => Or.elim hnpnq
      (λ (hnp : ¬p) => And.elim (λ (hp : p) _ => hnp hp) hpq)
      (λ (hnq : ¬q) => And.elim (λ _ (hq : q) => hnq hq) hpq)
    )
  )

example : ¬(p ∧ ¬p) :=
  (λ (hpnp : p ∧ ¬p) => And.elim
    (λ (hp : p) (hnp : ¬p) => hnp hp
    ) hpnp
  )

example : p ∧ ¬q → ¬(p → q) :=
  (λ (hpnq : p ∧ ¬q) => And.elim
    (λ (hp : p) (hnq : ¬q) =>
      (λ (hpq : p → q) => hnq (hpq hp)
      )
    ) hpnq
  )

example : ¬p → (p → q) :=
  (λ (hnp : ¬p) (hp : p) => absurd hp hnp
  )

example : (¬p ∨ q) → (p → q) :=
  (λ (hnpq : ¬p ∨ q) => Or.elim hnpq
    (λ (hnp : ¬p) => (λ (hp : p) => absurd hp hnp))
    (λ (hq : q) => (λ (_ : p) => hq))
  )

example : p ∨ False ↔ p := Iff.intro
  (λ (hpf : p ∨ False) => Or.elim hpf
    (λ (hp : p) => hp)
    (λ (hf : False) => False.elim hf)
  )
  (λ (hp : p) => Or.intro_left False hp
  )

example : p ∧ False ↔ False := Iff.intro
  (λ (hpf : p ∧ False) => And.elim
    (λ (_ : p) (hf : False) => hf
    ) hpf
  )
  (λ (hf : False) => False.elim hf
  )

#check Or.elim
#check Or.intro_right
#check Or.intro_left
#check And.elim
#check And.intro
#check Iff.elim
#check Iff.intro
#check absurd

example : (p → q) → (¬q → ¬p) := sorry

