From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e51_wake lin3e50_btrain lin3e82_tok lin3e51_sweepv lin3e136_dv lin3e203_ret lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition billD q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition nextD q V h := Z.to_nat (Z.of_nat h-billD q V).
Definition returnD q p I B :=
 (Z.of_nat (B+trainMass (S (S p))+14)+valueD p I+
  p4 (S (sizeD q p))-4*Z.of_nat (sizeD q p)+1)%Z.
Theorem train_return q p I X N h : scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) X N ->
 let z:=sizeD q p in let V:=valueD p I in
 (2*power z<=Z.of_nat h)%Z ->
 (0<=billD z V<=power z /\ Z.of_nat (nextD z V h)=Z.of_nat h-billD z V)%Z /\
 forall l j r, exists y,
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=returnD q p I (j+cl K1 [0] X+N.to_nat N)%nat)%Z /\
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train z (nextD z V h) r).
Proof.
 intros H M R z V U. destruct (crossD _ _ _ H M) as ((L & A & C) & Step).
 set (b:=chargeD q p) in *. fold z V in L,A,C,Step.
 assert (Z0:10<=z) by (unfold z,sizeD,z3;destruct H;lia).
 assert (Cost:(0<=billD z V<=power z)%Z).
 { pose proof (p4_Lp (z-1)) as T. replace (S (z-1)) with z in T by lia.
   unfold billD,power. rewrite <-p4_eq. replace (z+3) with (S (S (S z))) by lia.
   rewrite !fourS. rewrite fourS in A. lia. }
 split;[unfold nextD;lia|]. intros l j r.
 destruct (vobjXC_ok _ _ _ Step X N R l j ([S0]^^(h-b) *> r))
    as (W & G & n & P & Run & Len).
 cbn [objsV] in Run. rewrite !Nat2N.id,dts_dtsN in Run.
 cbn [olen1 clS firstOdd] in Len. rewrite Nat2N.id in Len.
 assert (D:Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat (N.to_nat G+(h-b)))).
 { destruct P as (E & F & T & B). split;[exact E|]. split;[exact F|]. split;[exact T|]. lia. }
 assert (D0:(p4 (S z)<=power z)%Z) by
   (unfold power;rewrite <-p4_eq;apply compare_p4;lia).
 destruct (death_V 0 z _ W _ ltac:(lia) D ltac:(lia) ltac:(lia)
   ltac:(unfold gdead,billD in *;lia) l n r) as (y & Path & Y).
 exists y. split.
 - unfold returnD,trainMass. fold z V. lia.
 - rewrite Nat2N.id,zsplit in Path. unfold end_train,nextD,billD. unfold gdead in Path.
   replace (Z.of_nat h-(V+p4 (S z)+8*Z.of_nat (Lp (z-1))+8))%Z with
   (-(V-Z.of_nat h)-p4 (S z)-8*Z.of_nat (Lp (z-1))-8)%Z by ring.
   replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. eapply evstep_trans;[exact Run|exact Path].
Qed.
