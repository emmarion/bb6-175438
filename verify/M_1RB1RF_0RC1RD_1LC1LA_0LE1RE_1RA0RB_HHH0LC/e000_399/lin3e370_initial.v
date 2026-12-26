From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e359_end.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wideD ka : upperP ka+5<=depthD ka /\ depthD ka<=upperP ka+upperP ka.
Proof.
 unfold depthD,sizeD,z3. rewrite upperSize. unfold spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
