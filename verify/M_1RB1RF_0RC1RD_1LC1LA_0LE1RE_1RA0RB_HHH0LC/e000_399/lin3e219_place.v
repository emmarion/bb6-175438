From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e115_entry lin3e89_pop lin3e92_crossz lin3e83_law lin3e92_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma entry8 ka a : 3<=ka -> EntryOKb ka a=true ->
 (0<=tok1 ka (i6K ka a)-2-roomK ka (a+4))%Z /\
 valOK ka (i8K ka a) 2 /\ (capK ka<=tokJ ka (i8K ka a) 2)%Z /\
 (0<=remT ka (i8K ka a) 2)%Z.
Proof.
 intros K T. unfold EntryOKb in T.
 rewrite !Bool.andb_true_iff,!Z.leb_le in T.
 assert (V:valOKh ka (i8K ka a) 2) by (apply vOKh_ok;tauto).
 assert (C:(capK ka<=tokJ ka (i8K ka a) 2)%Z) by tauto.
 split;[tauto|]. split;[apply (valOKh_valOK ka K _ _ V)|].
 split;[exact C|].
 destruct (remT_range ka K (i8K ka a) 2 (le_n 2)
    ltac:(unfold expOK,valOKh in *;lia) C) as [H _]. lia.
Qed.
