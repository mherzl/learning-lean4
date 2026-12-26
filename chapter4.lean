



-- ======================================
-- Problem 1
-- ~~~~~~~~~~~~~~~
section

variable (α : Type) (p q : α → Prop)

example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := Iff.intro
  (λ h1 : ∀ x, p x ∧ q x => And.intro
    (λ hx => And.elim (λ px _ => px) (h1 hx)
    )
    (λ hx => And.elim (λ _ qx => qx) (h1 hx)
    )
  )
  (λ h1 : (∀ x, p x) ∧ (∀ x, q x) =>
    (λ hx => And.elim
      (λ xpx xqx =>
        And.intro (xpx hx) (xqx hx)
      ) h1
    )
  )

example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
  (λ (h1 : ∀ x, p x → q x) (h2 : ∀ x, p x) =>
    (λ x => (h1 x) (h2 x)
    )
  )

example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
  (λ (xor : (∀ x, p x) ∨ (∀ x, q x)) =>
    (λ hx => Or.elim xor
      (λ (xpx : ∀ x, p x) => Or.intro_left (q hx) (xpx hx)
      )
      (λ (xqx : ∀ x, q x) => Or.intro_right (p hx) (xqx hx)
      )
    )
  )

end
-- ======================================
-- Problem 2
-- ~~~~~~~~~~~~~~~
section

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : α → ((∀ _ : α, r) ↔ r) :=
  (λ a => Iff.intro
    (λ xar : ∀ _ : α, r => xar a
    )
    (λ hr : r => (λ (_ : α) => hr)
    )
  )

example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := Iff.intro
  (λ xpr : ∀ x, p x ∨ r => Classical.byCases
    (λ (hr : r) => Or.intro_right (∀ x, p x) hr
    )
    (λ (hnr : ¬ r) => Or.intro_left r
      (λ hx => Or.elim (xpr hx)
        (λ hpx : p hx => hpx
        )
        (λ hr : r => absurd hr hnr
        )
      )
    )
  )
  (λ xpr : (∀ x, p x) ∨ r =>
    (λ hx => Or.elim xpr
      (λ xpx : ∀ x, p x => Or.intro_left r (xpx hx))
      (λ hr : r => Or.intro_right (p hx) hr)
    )
  )

example : (∀ x, r → p x) ↔ (r → ∀ x, p x) := Iff.intro
  (λ xrpx : ∀ x, r → p x =>
    (λ hr : r =>
      (λ hx => xrpx hx hr)
    )
  )
  (λ rxpx : r → ∀ x, p x =>
    (λ hx (hr : r) => rxpx hr hx
    )
  )

end
-- ======================================
-- Problem 3
-- ~~~~~~~~~~~~~~~
section

variable (men : Type) (barber : men)
variable (shaves : men → men → Prop)

example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
  have hb : shaves barber barber ↔ ¬ shaves barber barber := h barber
  have f : (shaves barber barber → ¬ shaves barber barber)
         → (¬ shaves barber barber → shaves barber barber)
         → False :=
         (λ (ab : shaves barber barber → ¬ shaves barber barber)
            (ba : ¬ shaves barber barber → shaves barber barber) =>
           have ns : ¬ shaves barber barber :=
             (λ (hs : shaves barber barber) => (ab hs) hs
             )
           have s : shaves barber barber := ba ns
           ns s
         )
  Iff.elim f hb

end
-- ======================================
-- Problem 4
-- ~~~~~~~~~~~~~~~
section

def even (n : Nat) : Prop := ∃ (k : Nat), n = 2*k

def prime (n : Nat) : Prop :=
  n > 1 ∧ ¬ ∃ (k : Nat), k>1 ∧ k<n ∧ (∃ (l : Nat), n = k*l)

def infinitely_many_primes : Prop :=
  ∀ (n : Nat), (∃ (m : Nat), m > n ∧ prime m)

def Fermat_prime (n : Nat) : Prop :=
  ∃ (k : Nat), n = 2 ^ (2 ^ k) + 1 ∧ prime n

def infinitely_many_Fermat_primes : Prop :=
  ∀ (n : Nat), (∃ (m : Nat), m > n ∧ Fermat_prime m)

def goldbach_conjecture : Prop :=
  ∀ (n : Nat), even n ∧ n ≥ 4 → ∃ (p q : Nat), prime p ∧ prime q ∧ n = p + q

def Goldbach's_weak_conjecture : Prop :=
  ∀ (n : Nat), ¬ (even n) ∧ n > 5 →
    ∃ (p q r : Nat), prime p ∧ prime q ∧ prime r ∧ n = p + q + r

def Fermat's_last_theorem : Prop :=
  ¬ ∃ (n x y z : Nat), n > 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x^n + y^n = z^n

end
-- ======================================
-- Problem 5
-- ~~~~~~~~~~~~~~~
section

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

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := Iff.intro
  (λ (hxpxqx : ∃ x, p x ∨ q x) => Exists.elim hxpxqx
    (λ hx hpxqx => Or.elim hpxqx
      (λ hpx => Or.intro_left (∃ x, q x) (Exists.intro hx hpx)
      )
      (λ hqx => Or.intro_right (∃ x, p x) (Exists.intro hx hqx)
      )
    )
  )
  (λ (hxpxxqx : (∃ x, p x) ∨ (∃ x, q x)) => Or.elim hxpxxqx
    (λ (hxpx : ∃ x, p x) => Exists.elim hxpx
      (λ hx hpx => 
        Exists.intro hx (Or.intro_left (q hx) hpx)
      )
    )
    (λ (hxqx : ∃ x, q x) => Exists.elim hxqx
      (λ hx hqx =>
        Exists.intro hx (Or.intro_right (p hx) hqx)
      )
    )
  )

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := Iff.intro
  (λ (hxpx : ∀ x, p x) =>
    (λ (hxnpx : ∃ x, ¬ p x) => Exists.elim hxnpx 
      (λ hx (hnpx : ¬ p hx) => hnpx (hxpx hx)
      )
    )
  )
  (λ (hnxnpx : ¬ (∃ x, ¬ p x)) =>
    (λ hx => byContradiction
      (λ (hnpx : ¬ p hx) =>  hnxnpx (Exists.intro hx hnpx)
      )
    )
  )

# check
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := Iff.intro
  (λ (hxpx : ∃ x, p x) => Exists.elim hxpx
    (λ hx hpx =>
      (λ (hxnpx : ∀ x, ¬ p x) => (hxnpx hx) hpx
      )
    )
  )
  (λ (hnxnpx : ¬ (∀ x, ¬ p x)) => byContradiction
    (λ (hnxpx : ¬ (∃ x, p x)) => 
      hnxnpx (λ hx (hpx : p hx) => 
        hnxpx (Exists.intro hx hpx)
      )
    )
  )

example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := Iff.intro
  (λ (hnxpx : ¬ ∃ x, p x) =>
    (λ hx hpx => hnxpx (Exists.intro hx hpx)
    )
  )
  (λ (hxnpx : ∀ x, ¬ p x) =>
    (λ (hxpx : ∃ x, p x) => Exists.elim hxpx hxnpx
    )
  )

# check
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := Iff.intro
  (λ h1 : ¬ ∀ x, p x => byContradiction
    (λ h2 : ¬ ∃ x, ¬ p x =>
      h1 (λ hx => byContradiction
        (λ (hnp : ¬ p hx) => h2 (Exists.intro hx hnp)
        )
      )
    )
  )
  (λ (hxnpx : ∃ x, ¬ p x) =>
    (λ (hxpx : ∀ x, p x) => Exists.elim hxnpx
      (λ hx (hnpx : ¬ p hx) => hnpx (hxpx hx)
      )
    )
  )

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := Iff.intro
  (λ (h1 : ∀ x, p x → r) =>
    (λ (h2 : ∃ x, p x) => h2.elim h1
    )
  )
  (λ (hxpxr : (∃ x, p x) → r) =>
    (λ hx (hpx : p hx) =>
      hxpxr (Exists.intro hx hpx)
    )
  )

example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := Iff.intro
  (λ (h1 : ∃ x, p x → r) =>
    have ⟨ wx, hpwr ⟩ := h1
    (λ (hxpx : ∀ x, p x) => hpwr (hxpx wx)
    )
  )
  (λ (h1 : (∀ x, p x) → r) => byCases
    (λ (h2 : ∀ x, p x) =>
      have hr : r := h1 h2
      Exists.intro a (λ (_ : p a) => hr)
    )
    (λ (h2 : ¬ (∀ x, p x)) => 
      byContradiction (λ h3 : ¬ ∃ x, p x → r =>
        have h4 : ∀ x, p x :=
          (λ hx => byContradiction
            (λ hnpx : ¬ p hx =>
              h3 (Exists.intro hx (λ hpx : p hx => absurd hpx hnpx)
              )
            )
          )
        h2 h4
      )
    )
  )

example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := Iff.intro
  (λ h1 : ∃ x, r → p x => Exists.elim h1
    (λ hx hrpx => (λ hr => Exists.intro hx (hrpx hr))
    )
  )
  (λ h1 : r → ∃ x, p x => byCases
    (λ hr : r =>
      have ⟨ hx, hpx ⟩ : ∃ x, p x := h1 hr
      Exists.intro hx (λ _ => hpx)
    )
    (λ hnr : ¬ r => Exists.intro a
      (λ hr : r => absurd hr hnr
      )
    )
  )

end
-- ======================================

