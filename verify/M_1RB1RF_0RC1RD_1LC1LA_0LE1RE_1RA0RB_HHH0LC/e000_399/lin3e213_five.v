From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e209_supply lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e210_pair lin3e212_edge lin3e115_entry lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem pair_loop ka nn a v l y r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z ->
 exists rho n mid last, shortfall ka a v rho n /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+
 hit ka a v rho n l y r /\ mergeTrace ka a v rho n l y r mid last /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+ last.
Proof.
 intros K F N G V.
 destruct (pair_short ka nn a v l (end_train (countT ka) y r) K F N G V) as (rho & n & H & P).
 destruct (merge_contact _ _ _ _ _ l y r K H) as (mid & last & M).
 pose proof (proj2 (contact_law _ _ _ _ _ H) l (mk6 *> end_train (countT ka) y r)) as R.
 pose proof (progress_evstep_trans _ _ _ _ P R) as T.
 exists rho,n,mid,last. split;[exact H|]. split;[exact T|]. split;[exact M|].
 destruct M as (_ & X & _ & Y & _).
 exact (progress_evstep_trans _ _ _ _ T (evstep_trans _ _ _ _ X Y)).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
