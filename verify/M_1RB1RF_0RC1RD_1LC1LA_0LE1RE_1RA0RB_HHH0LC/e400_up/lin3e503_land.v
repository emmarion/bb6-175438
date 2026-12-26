From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e9_unit lin3e12_unit2.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e12_inv2 lin3e503_price lin3e503_base lin3e38_win.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition full_land P r :=
 let Y:=(Y1 P r+4)%Z in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 256=128 /\
 solvent y 3 39 (P-3).
Theorem land_exact P r :
 (3<=P)%nat -> (LandB2 P r=true <-> full_land P r).
Proof.
 intro H. unfold LandB2,full_land,RloN2. cbv zeta.
 set (Y:=(Y1 P r+4)%Z). set (y:=Z.to_N Y).
 rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,!Z.leb_le.
 replace (lowW y P) with (lowW y (3+(P-3))) by (f_equal;lia).
 split.
 - intros (((((A & B) & C) & D) & E) & F).
   destruct (tail3 _) as [u|] eqn:R in F;[|discriminate].
   destruct (three_tail _ _ _ R) as (T & ->).
   split;[exact A|]. split;[exact B|]. split;[lia|].
   exact (conj (proj1 (base_three _ E) T) (proj1 (one_test _ _) F)).
 - intros (A & B & (C & D) & T & F).
   assert (E:y mod 4=0) by (pose proof (N.div_mod y 256 ltac:(lia));lia).
   split;[repeat split;lia|]. rewrite base_split,(proj2 (base_three _ E) T).
   change (above_base y 3 (P-3)++[pB;pD;pD]) with (wNF (above_base y 3 (P-3))).
   rewrite tail3_wNF. exact (proj2 (one_test _ _) F).
Qed.
Theorem full_land_sound P r : (3<=P)%nat -> full_land P r -> LandP2 P r.
Proof. intros K H. exact (LandB2_ok _ _ (proj2 (land_exact P r K) H)). Qed.
