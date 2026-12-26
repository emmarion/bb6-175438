From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_train lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e51_wake lin3e50_btrain lin3e82_tok lin3e51_sweepv lin3e213_train lin3e233_mark lin3e233_middle lin3e233_word lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition before_drop q p I j l h r dst :=
 let z:=sizeD q p in let V:=valueD p I in
 exists W n g, Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat g) /\
 dst=cfgK KV [0] W l n ([S0]^^g *> r) /\
 h-chargeD q p<=g /\
 (Z.of_nat (chargeD q p)+12*Z.of_nat z<=V<=p4 (S z))%Z /\
 (Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
  Z.of_nat (j+trainMass (S (S p))+14)+Z.of_nat h)%Z.
Theorem cross_only q p I X N h :
 scales3 q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) X N ->
 chargeD q p<=h ->
 forall l j r, exists dst,
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->* dst /\
 before_drop q p I (j+cl K1 [0] X+N.to_nat N) l h r dst.
Proof.
 intros H M R U l j r. destruct (crossD _ _ _ H M) as ((L & A & C) & Step).
 set (b:=chargeD q p) in *. set (z:=sizeD q p) in *. set (V:=valueD p I) in *.
 destruct (vobjXC_ok _ _ _ Step X N R l j ([S0]^^(h-b) *> r))
    as (W & G & n & P & Run & Len).
 cbn [objsV] in Run. rewrite !Nat2N.id,dts_dtsN in Run.
 cbn [olen1 clS firstOdd] in Len. rewrite Nat2N.id in Len.
 assert (D:Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat (N.to_nat G+(h-b)))).
 { destruct P as (E & F & T & B). split;[exact E|]. split;[exact F|]. split;[exact T|]. lia. }
 eexists. split.
 - replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact Run.
 - exists W,n,(N.to_nat G+(h-b)). split;[exact D|]. split;[rewrite zsplit;reflexivity|].
   split;[lia|]. split;[exact (conj L A)|]. unfold trainMass. lia.
Qed.
