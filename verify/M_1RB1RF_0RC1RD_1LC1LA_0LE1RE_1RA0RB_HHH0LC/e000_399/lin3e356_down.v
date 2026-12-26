From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e17_any lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e203_train lin3e136_dv lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem down_sum q W V g n :
 2<=q -> active q W V -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W)<=p4 (S q))%Z ->
 forall l r, exists y, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 ((Z.of_nat y+Z.of_nat (remains q V g)) mod 4=(Z.of_nat (n+cl KV [0%nat] W+g)+1) mod 4)%Z /\
 cfgK KV [0] W l n ([S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q (remains q V g) r).
Proof.
 intros H A B C T l r. destruct (covers _ _ _ _ H A C) as (M & D).
 destruct A as [L E]. pose proof (Ew_ub W) as U. rewrite L,E,<-p4_eq in U.
 assert (J:Rep (KV,[0],q,(V-Z.of_nat g)%Z) W (N.of_nat g)).
 { split;[intro F;rewrite F in L;cbn in L;lia|].
   split;[exact L|]. split; [reflexivity|]. unfold Eh;cbn [hv];lia. }
 destruct (death_V 0 q _ W _ H J ltac:(lia) ltac:(lia) D l n r) as (y & R & Y).
 rewrite Nat2N.id in R. exists y. split;[lia|]. split;[|exact R].
 unfold remains. rewrite Z2Nat.id by exact D. unfold gdead. clear - Y. lia.
Qed.
