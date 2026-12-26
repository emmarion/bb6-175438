From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross lin3e225_short lin3e225_path lin3e226_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exitSize n := trainExit (qHigh (level n)) (childP n).
Lemma exit_scale n :
 10<=childP n /\ childP n+4<=qHigh (level n)<=2*depth n+4 /\
 depth n<=exitSize n<=3*depth n+7.
Proof.
 pose proof (far_scales n) as L.
 destruct (older_sizes n) as (T & _).
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X).
 unfold exitSize,trainExit,childP,qHigh,level,upperP,Pnx,depth,height,sizeM,PEof in *.
 unfold sizeV in *. lia.
Qed.
Lemma parent_range n D :
 let q:=qHigh (level n) in (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 spanOK q (childP n) (value q D).
Proof.
 intros q B.
 destruct (exit_scale n) as (A & H & _). fold q in H.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (base_range q).
 unfold spanOK,value,childP in *. lia.
Qed.
