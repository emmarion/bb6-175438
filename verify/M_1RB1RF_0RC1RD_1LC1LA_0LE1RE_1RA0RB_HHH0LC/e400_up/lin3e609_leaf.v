From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e409_price lin3e197_span lin3e213_train lin3e233_mark lin3e233_train lin3e242_fall lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3k_phi lin3w_wipe lin3e605_rear lin3e609_death lin3e394_odd lin3e605_split lin3e476_step lin3e96_ind lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition deathCase (bare:bool) b := b mod 4=if bare then 0 else 1.
Theorem leaf_token bare u q e b c l a m G :
 let p:=farSize bare u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> deathCase bare b ->
 after_db q e b (right_at bare u) c l a m G ->
 exists X, c -[tm]->+ exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2)%Z.
Proof.
 intros p z y Scale U Far Top Case (Word & _ & Mid & Before).
 unfold deathCase in Case. destruct bare.
 - destruct Before as (W & n & g & R & Eq & _).
   pose proof (enough_train _ _ _ _ _ Scale Mid Far Top) as V.
   destruct (zero_death _ _ _ W _ l n Far V (eq_trans (crossed_residue _ _ _) Case) R)
    as (X & Run & _ & Price).
   rewrite Nat2N.id in Run. fold y in Price,Run.
   exists X. split.
   + rewrite Eq. unfold died in Run. unfold exit4,lin3w_wipe.CHr,lin3e197_span.behind.
     replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) in Run by lia. exact Run.
   + split;[pose proof (four_pos (S (S y)));lia|exact Price].
 - change (right_at false u) with (farS (FarO u)) in Before.
   replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
   destruct (costed q e p _ b _ l c Scale Far Top Mid Before) as (dst & Path & Out).
   destruct (return_price _ _ _ _ _ _ _ _ Scale Mid Far Top Case Out)
     as (X & -> & B).
   exists X. exact (conj Path B).
Qed.
