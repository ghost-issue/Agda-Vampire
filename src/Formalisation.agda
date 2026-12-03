{-# OPTIONS --safe #-}
open import Function
open import Data.Product
open import Data.Unit
open import Data.Empty
open import Data.Nat
open import Data.List as List
open import Data.Fin
open import Relation.Binary.PropositionalEquality

module Formalisation
  (funext : {A : Set} {B : A → Set} {f g : (x : A) → B x}
         → (∀ x → f x ≡ g x) → f ≡ g) where

variable
  X Y      : Set
  x y      : X
  xs ys zs : List X

-- 
data Insert {X : Set} : X → List X → List X → Set where
  zero :                  Insert x      ys  (x ∷ ys)
  suc  : Insert x ys zs → Insert x (y ∷ ys) (y ∷ zs)

-- insertExample : Insert 5 (1 ∷ 2 ∷ 3 ∷ []) (1 ∷ 2 ∷ 5 ∷ 3 ∷ [])
-- insertExample = suc (suc zero)


module _
  (Fun Pred : Set) (arityF : Fun → ℕ) (arityP : Pred → ℕ)
  (rigid flexible : ℕ) where

  -- Fin : ℕ → Set
  -- Fin n : 0 ~ n-1 
  data Term : Set where
    rvar : Fin rigid                                 → Term
    fvar : Fin flexible                              → Term
    fun  : (fsym : Fun) → (Fin (arityF fsym) → Term) → Term

  data Atom : Set where
    prd  : (psym : Pred) → (Fin (arityP psym) → Term) → Atom
    eqn  : Term → Term                                → Atom

  data Conclusion : Set where
    definite : Atom → Conclusion
    goal     :        Conclusion

  Horn : Set
  Horn = List Atom × Conclusion

  variable
    a a'         : Atom
    c d          : Conclusion
    p p' q q' r  : List Atom
    s s' t t'    : Term
    A            : Term → Atom   -- A[l] ≡ A l
    psym         : Pred

  Sub : Set
  Sub = Fin flexible → Term

  -- Fin n : 0 ~ n-1 
  -- ts : Fin (arityF fsym) → Term
  -- x  : Fin (arityF fsym)
  subT : Sub → Term → Term
  subT σ (rvar x)      = rvar x
  subT σ (fvar x)      = σ x
  subT σ (fun fsym ts) = fun fsym (λ x → subT σ (ts x))

  -- Fin n : 0 ~ n-1 
  -- ts : Fin (arityP psym) → Term
  -- x  : Fin (arityP psym)
  subA : Sub → Atom → Atom
  subA σ (prd psym ts) = prd psym λ x → subT σ (ts x)
  subA σ (eqn x    y ) = eqn (subT σ x) (subT σ y)

  subC : Sub → Conclusion → Conclusion
  subC σ (definite x) = definite (subA σ x)
  subC σ goal         = goal
  
  --           A
  -- Term -----------> Atom
  --  |                |
  --  | subT           | subA == map subT
  --  v                v
  -- Term -----------> Atom
  --           A
  --RespectsSub : (Term → Atom) → Set
  --RespectsSub A = ∀ (σ : Sub) (t : Term) → A (subT σ t) ≡ subA σ (A t)
  
  data MapA (R : Term → Term → Set) : Atom → Atom → Set where
    prd : {ts ts' : Fin (arityP psym) → Term} → (∀ (i : Fin (arityP psym)) → R (ts i) (ts' i)) → MapA R (prd psym ts) (prd psym ts')
    eqn : {t₁ t₂ t₃ t₄ : Term}                                             → R t₁ t₃ → R t₂ t₄ → MapA R (eqn t₁ t₂) (eqn t₃ t₄)
    

  RespectsRel : (Term → Atom) → Set₁
  RespectsRel A =  ∀ (t t' : Term) (R : Term → Term → Set) → R t t' → MapA R (A t) (A t')
  
  data HVCC : Horn → Set₁ where
    -- elim clause
    res    : HVCC (p , definite a)
           → HVCC (q , c)
           → Insert a' q' q
           → (σ : Sub) → subA σ a ≡ subA σ a'
           → r ≡ List.map (subA σ) p ++ List.map (subA σ) q'
           → d ≡ subC σ c
           → HVCC (r , d)
    sup·l  : HVCC (p , definite (eqn s t)) 
           → HVCC (q , c)
           → RespectsRel A
           → Insert (A s') q' q
           → (σ : Sub) → subT σ s ≡ subT σ s'
           → r ≡ subA σ (A t) ∷ List.map (subA σ) p ++ List.map (subA σ) q'
           → d ≡ subC σ c
           → HVCC (r , d)
    sup·r  : HVCC (p , definite (eqn s t))
           → HVCC (q , definite (A s'))
           → RespectsRel A
           → (σ : Sub) → subT σ s ≡ subT σ s'
           → r ≡ List.map (subA σ) p ++ List.map (subA σ) q
           → d ≡ subC σ (definite (A t))
           → HVCC (r , d)
    
    -- elim atom
    fac    : HVCC (q , c)   -- q ≡ insert a (insert a' p') q
           → Insert a  p  q
           → Insert a' p' p
           → (σ : Sub) → subA σ a ≡ subA σ a'
           → r ≡ List.map (subA σ) (a' ∷ p') 
           → d ≡ subC σ c
           → HVCC (r , d)
    eq·res : HVCC (p , c)
           → Insert (eqn s t) p' p
           → (σ : Sub) → subT σ s ≡ subT σ t
           → r ≡ List.map (subA σ) p'
           → d ≡ subC σ c
           → HVCC (r , d)

    -- axiom
    eq·sym : HVCC (p , definite (eqn s t))
           → HVCC (p , definite (eqn t s))

  record Structure : Set₁ where
    field
      D    : Set
      funI : (f : Fun)  → (Fin (arityF f) → D) → D
      prdI : (p : Pred) → (Fin (arityP p) → D) → Set

  module Semantics (M  : Structure)
                   (ρr : Fin rigid    → Structure.D M)
                    where
    open Structure M

    -- Fin n : 0 ~ n-1 
    -- ts : Fin (arityF fsym) → Term
    -- i  : Fin (arityF fsym)
    ⟦_⟧T : Term → (Fin flexible → D) → D
    ⟦ rvar x      ⟧T ρf = ρr x
    ⟦ fvar x      ⟧T ρf = ρf x
    ⟦ fun fsym ts ⟧T ρf = funI fsym (λ i → ⟦ ts i ⟧T ρf)

    ⟦_⟧A : Atom → (Fin flexible → D) → Set
    ⟦ prd psym ts ⟧A ρf = prdI psym (λ i → ⟦ ts i ⟧T ρf)
    ⟦ eqn x    y  ⟧A ρf = ⟦ x ⟧T ρf ≡ ⟦ y ⟧T ρf

    ⟦_⟧LA : List Atom → (Fin flexible → D) → Set
    ⟦ []    ⟧LA ρf = ⊤
    ⟦ a ∷ p ⟧LA ρf = ⟦ a ⟧A ρf × ⟦ p ⟧LA ρf
    
    -- split ++ from ⟦ p ++ q ⟧LA ρf
    split-++ : (p q : List Atom) → (ρf : Fin flexible → D) → ⟦ p ++ q ⟧LA ρf → ⟦ p ⟧LA ρf × ⟦ q ⟧LA ρf
    split-++ []      q ρf ⟦p++q⟧ = tt , ⟦p++q⟧
    split-++ (x ∷ p) q ρf (⟦x⟧ , ⟦p++q⟧) with split-++ p q ρf ⟦p++q⟧
    ...                                 | ⟦p⟧ , ⟦q⟧ = (⟦x⟧ , ⟦p⟧) , ⟦q⟧
    
    ⟦_⟧C : Conclusion → (Fin flexible → D) → Set
    ⟦ definite a ⟧C ρf = ⟦ a ⟧A ρf
    ⟦ goal       ⟧C ρf = ⊥
    
    ⟦_⟧H : Horn → (Fin flexible → D) → Set
    ⟦ p , c ⟧H ρf = ⟦ p ⟧LA ρf → ⟦ c ⟧C ρf

    -- instantiation
    -- λi → ⟦σi⟧T ρf
    inst : (ρf : Fin flexible → D) → (σ : Fin flexible → Term) → Fin flexible → D
    inst ρf σ = λ i → ⟦ σ i ⟧T ρf

    -- ⟦ σ t ⟧
    -- ⟦_⟧T ρf : .... → ... "D"
    -- i : Fin flexible
    subT-lemma : (σ : Sub) → (ρf : Fin flexible → D) → (t : Term) 
               → ⟦ subT σ t ⟧T ρf ≡ ⟦ t ⟧T (inst ρf σ)
    subT-lemma σ ρf (rvar x)      = refl
    subT-lemma σ ρf (fvar x)      = refl
    subT-lemma σ ρf (fun fsym ts) = cong (funI fsym) (funext λ i → subT-lemma σ ρf (ts i))

    ----------------------------
    -- Var name
    -- ⟦w⟧     := ⟦w⟧ (inst ρf σ)
    -- ⟦w⟧ρf   := ⟦w⟧ ρf
    -- ⟦σw⟧ρf  := ⟦σw⟧ ρf
    -- ⟦tsi⟧ρf := ⟦ts i⟧ ρf 
    -- ⟦σtsi⟧ := ⟦σ ts i⟧ ρf 
    ----------------------------

    -- ⟦ σ a ⟧
    subA-lemma : (σ : Sub) → a' ≡ subA σ a → (ρf : Fin flexible → D) 
               → ⟦ a ⟧A (inst ρf σ) → ⟦ a' ⟧A ρf
    subA-lemma {a = prd psym ts}            σ eq ρf ⟦ts⟧   = let
                                                              ⟦a'⟧ρf≡⟦σtsz⟧ = cong (λ e → (⟦ e ⟧A ρf)) eq
                                                              ⟦σtsz⟧       = subst (prdI psym) (sym (funext λ i → subT-lemma σ ρf (ts i))) ⟦ts⟧
                                                            in
                                                              subst id (sym ⟦a'⟧ρf≡⟦σtsz⟧) ⟦σtsz⟧
    subA-lemma {a' = eqn w x} {a = eqn y z} σ eq ρf ⟦y⟧≡⟦z⟧ = let
                                                              ⟦w⟧ρf≡⟦x⟧ρf∘≡∘⟦σy⟧≡⟦σz⟧ = cong (λ e → (⟦ e ⟧A ρf)) eq 
                                                              ⟦σy⟧≡⟦y⟧     = subT-lemma σ ρf y
                                                              ⟦σz⟧≡⟦z⟧     = subT-lemma σ ρf z
                                                              ⟦σy⟧≡⟦σz⟧    = trans ⟦σy⟧≡⟦y⟧ (trans ⟦y⟧≡⟦z⟧ (sym ⟦σz⟧≡⟦z⟧))
                                                            in 
                                                              subst id (sym ⟦w⟧ρf≡⟦x⟧ρf∘≡∘⟦σy⟧≡⟦σz⟧) ⟦σy⟧≡⟦σz⟧

    -- ⟦ σ a ⟧ backword
    subA-lemma⁻ : (σ : Sub) → a' ≡ subA σ a → (ρf : Fin flexible → D)
                → ⟦ a' ⟧A ρf → ⟦ a ⟧A (inst ρf σ)
    subA-lemma⁻ {a = prd psym ts}               σ eq ρf ⟦a'⟧ρf     = let
                                                                        ⟦σtsi⟧→⟦tsi⟧ = subst (prdI psym) (funext λ i → subT-lemma σ ρf (ts i))
                                                                        ⟦σtsi⟧      = subst id (cong (λ e → (⟦ e ⟧A ρf)) eq) ⟦a'⟧ρf
                                                                     in 
                                                                        ⟦σtsi⟧→⟦tsi⟧ ⟦σtsi⟧
    subA-lemma⁻ {a' = eqn w x} {a = eqn y z}    σ eq ρf ⟦w⟧ρf≡⟦x⟧ρf = let
                                                                        ⟦σy⟧≡⟦σz⟧ =(subst id (cong (λ e → ⟦ e ⟧A ρf) eq) ⟦w⟧ρf≡⟦x⟧ρf)
                                                                        ⟦σy⟧≡⟦y⟧   = subT-lemma σ ρf y
                                                                        ⟦σz⟧≡⟦z⟧   = subT-lemma σ ρf z
                                                                     in
                                                                        trans (sym ⟦σy⟧≡⟦y⟧) (trans ⟦σy⟧≡⟦σz⟧ ⟦σz⟧≡⟦z⟧)
  
    unifyT-lemma : (σ : Sub) → subT σ t ≡ subT σ t' → (ρf : Fin flexible → D)
                 → ⟦ t ⟧T (inst ρf σ) ≡ ⟦ t' ⟧T (inst ρf σ)
    unifyT-lemma {t} {t'} σ σt≡σt' ρf = let 
                                           ⟦σt⟧≡⟦σt'⟧     = cong (λ e → (⟦ e ⟧T ρf)) σt≡σt'
                                           ⟦σt⟧≡⟦t⟧   = subT-lemma σ ρf t
                                           ⟦σt'⟧≡⟦t'⟧ = subT-lemma σ ρf t'
                                        in
                                           trans (trans (sym ⟦σt⟧≡⟦t⟧) ⟦σt⟧≡⟦σt'⟧) ⟦σt'⟧≡⟦t'⟧
                                           
    remove-prd₁ : {psym psym' : Pred} {ts : Fin (arityP psym) → Term} {ts' : Fin (arityP psym') → Term} → prd psym ts ≡ prd psym' ts' → psym ≡ psym'
    remove-prd₁ refl = refl
    
    remove-prd₂ : {psym : Pred} {ts ts' : Fin (arityP psym) → Term} → prd psym ts ≡ prd psym ts' → ts ≡ ts'
    remove-prd₂ refl = refl
    
    unifyA-lemma : (σ : Sub) → subA σ a ≡ subA σ a' → (ρf : Fin flexible → D)
                 → ⟦ a ⟧A (inst ρf σ) → ⟦ a' ⟧A (inst ρf σ)
    unifyA-lemma {a = prd psym ts} {a' = prd psym₁ ts₁} σ σa≡σa' ρf ⟦a⟧ with remove-prd₁ σa≡σa'
    unifyA-lemma {a = prd psym ts} {a' = prd .psym ts₁} σ σa≡σa' ρf ⟦a⟧ | refl = subst id (cong (prdI psym) (funext (λ i → unifyT-lemma {ts i} {ts₁ i} σ (cong (λ x → x i) (remove-prd₂ σa≡σa')) ρf))) ⟦a⟧
    unifyA-lemma {a = eqn x x₁}    {a' = eqn x₂ x₃}     σ σa≡σa' ρf ⟦x⟧≡⟦x₁⟧  =  let
                                                                                        ⟦σx⟧≡⟦σx₁⟧∘≡∘⟦σx₂⟧≡⟦σx₃⟧ = cong (λ e → ⟦ e ⟧A ρf) σa≡σa'
                                                                                        ⟦σx⟧≡⟦x⟧   = subT-lemma σ ρf x
                                                                                        ⟦σx₁⟧≡⟦x₁⟧ = subT-lemma σ ρf x₁
                                                                                        ⟦σx₂⟧≡⟦x₂⟧ = subT-lemma σ ρf x₂
                                                                                        ⟦σx₃⟧≡⟦x₃⟧ = subT-lemma σ ρf x₃
                                                                                        ⟦x⟧≡⟦x₁⟧∘≡∘⟦x₂⟧≡⟦x₃⟧ = trans (sym (cong₂ _≡_ ⟦σx⟧≡⟦x⟧ ⟦σx₁⟧≡⟦x₁⟧)) (trans ⟦σx⟧≡⟦σx₁⟧∘≡∘⟦σx₂⟧≡⟦σx₃⟧ (cong₂ _≡_ ⟦σx₂⟧≡⟦x₂⟧ ⟦σx₃⟧≡⟦x₃⟧))
                                                                                      in
                                                                                        subst id ⟦x⟧≡⟦x₁⟧∘≡∘⟦x₂⟧≡⟦x₃⟧ ⟦x⟧≡⟦x₁⟧
    
    remove-definite : definite a' ≡ definite a → a' ≡ a
    remove-definite refl = refl

    -- d ≡ subC σ c
    -- ⟦subC σ c⟧C ρf == ⟦c⟧C (λ i → ⟦σi⟧T ρf), why?
    -- ⟦d⟧∁ ρf
    -- i  : Fin flexible
    -- σ  : Fin flexible → Term
    -- ρf : Fin flexible → D
    subC-lemma : (σ : Sub) → d ≡ subC σ c → (ρf : Fin flexible → D) → ⟦ c ⟧C (inst ρf σ) → ⟦ d ⟧C ρf
    subC-lemma {d = definite a'} {c = definite a} σ eq ρf ⟦a⟧ = subA-lemma σ (remove-definite eq) ρf ⟦a⟧
    subC-lemma {c = goal}                         σ eq ρf ()
    
    Insert-⟦⟧LA : {a : Atom} → {p q : List Atom} → (ρf : Fin flexible → D) → Insert a p q → ⟦ a ⟧A ρf → ⟦ p ⟧LA ρf → ⟦ q ⟧LA ρf
    Insert-⟦⟧LA ρf zero      ⟦a⟧ρf ⟦p⟧ρf = ⟦a⟧ρf , ⟦p⟧ρf
    Insert-⟦⟧LA ρf (suc ins) ⟦a⟧ρf ⟦p⟧ρf = proj₁ ⟦p⟧ρf , Insert-⟦⟧LA ρf ins ⟦a⟧ρf (proj₂ ⟦p⟧ρf)
    
    -- why {a = x'} is needed ?
    subLA-lemma : (σ : Sub) → (ρf : Fin flexible → D) → ⟦ List.map (subA σ) p ⟧LA ρf → ⟦ p ⟧LA (inst ρf σ)
    subLA-lemma {[]}      σ ρf ⟦[]⟧ = ⟦[]⟧
    subLA-lemma {x' ∷ p'} σ ρf ⟦σp⟧ = subA-lemma⁻ {a = x'} σ refl ρf (proj₁ ⟦σp⟧) , subLA-lemma σ ρf (proj₂ ⟦σp⟧)
    
    MapA-lemma : (ρf : Fin flexible → D) → MapA (λ t₁ t₂ → ⟦ t₁ ⟧T ρf ≡ ⟦ t₂ ⟧T ρf) a a' → ⟦ a ⟧A ρf ≡ ⟦ a' ⟧A ρf
    MapA-lemma ρf (prd x)    = cong (λ x → prdI _ x) (funext x)
    MapA-lemma ρf (eqn x x₁) = cong₂ (_≡_) x x₁
    
    toAgda : HVCC (p , c) → (ρf : Fin flexible → D) → ⟦ p , c ⟧H ρf
    toAgda (res {p = p} {q' = q'}                   p→a   a'∧q'→c       ins        σ σa≡σa' σp∧σq'     σc)  ρf = λ ⟦p₁⟧ → subC-lemma σ σc ρf (

                                                                                                      let 
                                                                                                          ⟦t1⟧     = toAgda p→a (inst ρf σ)
                                                                                                          ⟦t2⟧     = toAgda a'∧q'→c (inst ρf σ)
                                                                                                          ⟦p⟧      = subLA-lemma σ ρf (proj₁ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (subst id (cong (λ x → ⟦ x ⟧LA ρf) σp∧σq') ⟦p₁⟧)))
                                                                                                          ⟦q'⟧     = subLA-lemma σ ρf (proj₂ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (subst id (cong (λ x → ⟦ x ⟧LA ρf) σp∧σq') ⟦p₁⟧)))
                                                                                                          ⟦a⟧      = ⟦t1⟧ ⟦p⟧
                                                                                                      in
                                                                                                          ⟦t2⟧ (Insert-⟦⟧LA (inst ρf σ) ins (unifyA-lemma σ σa≡σa' ρf ⟦a⟧) ⟦q'⟧)
                                                                                                                                            )
    toAgda (sup·l {p = p} {s = s} {t = t} {A = A} {s' = s'}{q' = q'} p→s=t as'∧q'→c resp ins        σ σs≡σs' σat∧σp∧σq' σc)  ρf = λ ⟦p₁⟧ → subC-lemma σ σc ρf (
                                                                                                      let 
                                                                                                          ⟦t1⟧ = toAgda p→s=t   (inst ρf σ)
                                                                                                          ⟦t2⟧ = toAgda as'∧q'→c (inst ρf σ)
                                                                                                          -- subA σ At ≡ subA σ At
                                                                                                          ⟦at⟧ = subA-lemma⁻ {a = (A t)} σ refl ρf (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq') ⟦p₁⟧))
                                                                                                          ⟦p⟧  = subLA-lemma σ ρf (proj₁ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq') ⟦p₁⟧))))
                                                                                                          ⟦q'⟧ = subLA-lemma σ ρf (proj₂ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq') ⟦p₁⟧))))
                                                                                                          ⟦s'⟧≡⟦t⟧   = trans (sym (unifyT-lemma {s} {s'} σ σs≡σs' ρf)) (⟦t1⟧ ⟦p⟧)
                                                                                                      in
                                                                                                          ⟦t2⟧ (Insert-⟦⟧LA (inst ρf σ) ins (subst id (MapA-lemma (inst ρf σ) (resp t s' (λ t₁ t₂ → ⟦ t₁ ⟧T (inst ρf σ) ≡ ⟦ t₂ ⟧T (inst ρf σ)) (sym (⟦s'⟧≡⟦t⟧)))) ⟦at⟧) ⟦q'⟧)
                                                                                                                                            )
    toAgda (sup·r {p = p} {s = s} {t = t} {q = q} {A = A} {s' = s'} p→s=t q→as' resp      σ σs≡σs' σp∧σq      σat)  ρf = λ ⟦p₁⟧ → subC-lemma σ σat ρf (
                                                                                                      let
                                                                                                          ⟦t1⟧      = toAgda p→s=t   (inst ρf σ)
                                                                                                          ⟦t2⟧      = toAgda q→as'   (inst ρf σ)
                                                                                                          ⟦p⟧       = subLA-lemma σ ρf (proj₁ (split-++ (List.map (subA σ) p) (List.map (subA σ) q) ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp∧σq) ⟦p₁⟧)))
                                                                                                          ⟦q⟧       = subLA-lemma σ ρf (proj₂ (split-++ (List.map (subA σ) p) (List.map (subA σ) q) ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp∧σq) ⟦p₁⟧)))
                                                                                                          ⟦s'⟧≡⟦t⟧   = trans (sym (unifyT-lemma {s} {s'} σ σs≡σs' ρf)) (⟦t1⟧ ⟦p⟧)
                                                                                                          ⟦As'⟧     = ⟦t2⟧ ⟦q⟧
                                                                                                      in
                                                                                                          subst id (MapA-lemma (inst ρf σ) (resp s' t (λ t₁ t₂ → ⟦ t₁ ⟧T (inst ρf σ) ≡ ⟦ t₂ ⟧T (inst ρf σ)) (⟦s'⟧≡⟦t⟧))) ⟦As'⟧ 
                                                                                                                                             )
    toAgda (fac {a = a} {a' = a'}                           a∧a'∧p'→c insa insa'  σ σa≡σa' σa'∧σp' σc) ρf = λ ⟦p⟧ → subC-lemma σ σc ρf   (
                                                                                                      let
                                                                                                          ⟦t⟧  = toAgda a∧a'∧p'→c  (inst ρf σ)
                                                                                                          -- subA σ a ≡ subA σ a
                                                                                                          ⟦a⟧  = subA-lemma⁻ {a = a} σ refl ρf (subst id (sym (cong (λ e → ⟦ e ⟧A ρf) σa≡σa')) (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧)))
                                                                                                          -- subA σ a' ≡ subA σ a'
                                                                                                          ⟦a'⟧ = subA-lemma⁻ {a = a'} σ refl ρf (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧))
                                                                                                          ⟦p'⟧ = subLA-lemma σ ρf  (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧))
                                                                                                      in
                                                                                                          ⟦t⟧ (Insert-⟦⟧LA (inst ρf σ) insa ⟦a⟧ (Insert-⟦⟧LA (inst ρf σ) insa' ⟦a'⟧ ⟦p'⟧))
                                                                                                                                        )
    toAgda (eq·res {s = s} {t = t}                          s=t∧p'→c   ins σ σs≡σt σp' σc)  ρf = λ ⟦p⟧ → subC-lemma σ σc ρf (
                                                                                                      let
                                                                                                          ⟦t⟧    = toAgda s=t∧p'→c (inst ρf σ)
                                                                                                          ⟦p'⟧   = (subLA-lemma σ ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp') ⟦p⟧))
                                                                                                          ⟦s⟧≡⟦t⟧ = unifyT-lemma {s} {t} σ σs≡σt ρf
                                                                                                      in
                                                                                                          ⟦t⟧ (Insert-⟦⟧LA (inst ρf σ) ins ⟦s⟧≡⟦t⟧ ⟦p'⟧)
                                                                                                                            )
    toAgda (eq·sym p→s=t                                                         )          ρf = sym ∘ toAgda p→s=t ρf