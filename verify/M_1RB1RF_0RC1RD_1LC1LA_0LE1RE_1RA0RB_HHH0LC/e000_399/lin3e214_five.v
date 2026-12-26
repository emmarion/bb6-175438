From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e213_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_sizes ka : 3<=ka ->
 10<=countT ka /\ countT ka<=sizeM ka<=2*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold countT,tsize,sizeM,PEof,PK. lia.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
