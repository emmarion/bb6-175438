From BusyCoq Require TM.
From L3 Require lin3e213_contact.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e205_turn lin3e197_span lin3e359_end lin3e360_gap lin3e360_pair lin3e361_train lin3e361_merge lin3e361_rear lin3e361_zero lin3e361_end lin3e483_gap lin3e483_back lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid_before ka i y b l r src :=
 let p:=PK ka in
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\ short_space p g /\ long_space p b /\
 (Z.of_nat (zerosE p g b)=Z.of_nat b+lin3e213_contact.base (sizeE p)-valueE p g /\
  12*p4 (sizeE p)<=Z.of_nat (remainE p g b))%Z /\
 src -[tm]->+ stackE p g b l [2;t] r.
Theorem before_return ka i c y b v l r src :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z -> Z.of_nat b=leftE ka i c v ->
 src -[tm]->+ input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) ->
 paid_before ka i y b l r src.
Proof.
 intros K J B Y L V G Run.
 destruct (retreat ka i c y K J B Y L)
   as (j & g & t & Bj & C & E & T & F & Sg & Path).
 pose proof (long_rear ka i c v b K ltac:(lia) V G) as Sb.
 destruct (short_zero _ _ _ Sg Sb) as (Zg & End).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact E|]. split;[exact T|].
 split;[exact F|]. split;[exact Sg|]. split;[exact Sb|]. split;[exact Zg|].
 exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ (Path l b r) (End l [2;t] r))).
Qed.
