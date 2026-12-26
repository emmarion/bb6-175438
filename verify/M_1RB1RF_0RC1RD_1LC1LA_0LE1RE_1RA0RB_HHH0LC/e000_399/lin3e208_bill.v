From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e93_sweep lin3e204_marker lin3e204_body lin3e82_tok.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem parent_bill q I W G y :
 1<=q -> Rep (KE,[0],q,I) W G -> (16*Z.of_nat q+24<=I)%Z ->
 headroom q+12*S q+2<=y -> (0<=gdead (S q) (postI I y))%Z ->
 forall l n r, exists u, (Z.of_nat u = Z.of_nat (n+cl KE [0%nat] W+N.to_nat G)+4*I+3+p4 (S (S q))-4*Z.of_nat q)%Z /\ (p4 (S (S q)) <= Z.of_nat u)%Z /\
 cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> mk6 *> postY y r) -[tm]->*
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S q) (postI I y) r).
Proof.
 intros A H F B D l n r.
 set (g:=y-2-headroom q).
 destruct (vmkC_ok _ _ _ _ _ (mark _ _ F) H l n ([S0]^^g *> mk6 *> r))
   as (T & U & k & M & R & C).
 assert (P:Rep (KE,[0],S q,postI I y) T (N.of_nat (N.to_nat U+g))).
 { destruct M as (NE & L & K & E). split;[exact NE|]. split;[exact L|].
   split;[exact K|]. unfold postI,g;lia. }
 destruct (death_E _ _ _ _ _ ltac:(exact (le_n_S _ _ A)) P
   ltac:(unfold postI,g;unfold headroom in *;lia) ltac:(unfold g;lia) D l k (mk6 *> r)) as (u & Y & Cost).
 cbn [clS] in C. rewrite Nat2N.id in C. exists u. split;[unfold postI,g in *;lia|]. split;[unfold postI,g,headroom in *;lia|]. rewrite post_split by lia.
 rewrite Nat2N.id in R,Y.
 replace (y-2) with (headroom q+g) by (unfold g;lia).
 rewrite zsplit. rewrite zsplit in Y.
 eapply evstep_trans;[exact R|exact Y].
Qed.
