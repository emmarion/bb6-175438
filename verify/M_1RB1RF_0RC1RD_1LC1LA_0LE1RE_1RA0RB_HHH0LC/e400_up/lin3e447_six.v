From L3 Require lin3e445_loop lin3e445_stride lin3e446_cuts lin3e447_space.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e445_loop lin3e445_stride lin3e446_cuts lin3e447_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition prefix6 q:=Nat.min 423 (424-18*(q-801)).
Local Opaque root_price lin3e445_root.RootBoth.
Lemma ready_line q : 801<=q<=823 ->
 0<prefix6 (q+1)<=prefix6 q /\ root_price 6 false 3 24 q (prefix6 (q+1)).
Proof.
 intro H. split;[unfold prefix6;lia|].
 replace (prefix6 (q+1)) with (line6 (q-800)) by (unfold prefix6,line6;lia).
 pose proof (price6 (q-800) ltac:(lia)) as E.
 replace (800+(q-800)) with q in E by lia. exact E.
Qed.
Lemma range6 q : 801<=q<801+22 -> ready_root 2 false 3 24 prefix6 q.
Proof.
 intro H. destruct (ready_line q ltac:(lia)) as [P F].
 exact (conj P (conj (budget6 q ltac:(lia)) F)).
Qed.
