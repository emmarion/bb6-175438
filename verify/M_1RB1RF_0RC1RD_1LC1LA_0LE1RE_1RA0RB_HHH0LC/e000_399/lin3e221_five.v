From BusyCoq Require TM.
From L3 Require lin3e115_entry lin3e212_place lin3e218_pair lin3e219_path lin3e220_choice lin3e221_full lin3e221_loop lin3e221_moves lin3e221_partial lin3e221_place lin3e36_resK lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e115_entry lin3e212_place lin3e218_pair lin3e219_path lin3e220_choice lin3e221_place lin3e221_full lin3e221_partial lin3e221_loop lin3e221_moves.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem three_pairs n N k nn nn' a v g h l r c :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 basePair ka k=a -> 2*S (S (S k))<=N ->
 ready_pair n nn a v g h -> fitsK ka nn' -> a+8<=nn' ->
 PairInv n N k 0 (Placed (tailgap ka a v)) l (rearTrains n g h r) c ->
 exists c', c -[tm]->+ c' /\ PairInv n N (S (S (S k))) 1
   (Returned (countM ka i 3)) l (frozenM ka i 1 w (suffix8 n a v g h r)) c'.
Proof.
 intros ka i w A J H F Y P.
 destruct (first_moves n k nn nn' a v g h (proj1 P) A H F Y) as (U & V & W).
 pose proof (OneMove _ _ _ _ _ _ _ _ r U) as X.
 pose proof (ThenMove _ _ _ _ _ _ _ _ _ _ _ _ (suffix8 n a v g h r) X V) as Z0.
 pose proof (ThenMove _ _ _ _ _ _ _ _ _ _ _ _ (suffix8 n a v g h r) Z0 W) as Z1.
 exact (iterate_pairs _ _ _ _ _ _ _ _ _ _ _ _ Z1 J P).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e213_pair.sizeM lin3e218_return.depth lin3e137_cnt.cntA lin3e78_old.chk.
