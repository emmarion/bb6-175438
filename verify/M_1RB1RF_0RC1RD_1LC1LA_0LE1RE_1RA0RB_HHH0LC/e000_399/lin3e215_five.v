From BusyCoq Require TM.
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
From L3 Require Import lin3e35_kap lin3e209_supply lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e210_pair lin3e212_edge lin3e115_entry lin3e213_five lin3e214_end lin3e214_five lin3e215_cut lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stopped ka a v rho n l y r :=
 stopO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n)
   (waiting ka a l) y r.
Definition landed ka a v rho n y :=
 testO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n) y.
Theorem pair_stop ka nn a v l y r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z ->
 (p4 (countT ka)<=Z.of_nat y)%Z ->
 exists rho n mid last, shortfall ka a v rho n /\
 mergeTrace ka a v rho n l y r mid last /\
 landed ka a v rho n y /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+
   stopped ka a v rho n l y r.
Proof.
 intros K F A G V Y.
 destruct (pair_loop ka nn a v l y r K F A G V) as (rho & n & mid & last & H & _ & T & L).
 pose proof T as (_ & _ & _ & _ & R).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y R)
  as (J & P).
 exists rho,n,mid,last. exact (conj H (conj T (conj J (progress_evstep_trans _ _ _ _ L P)))).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
