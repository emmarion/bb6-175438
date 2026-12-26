From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e626_kind.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Definition tailH (q:nat) (Rw:list run) :=
 exists s p rho v,rho<4 /\ lin3e626_kind.payBand p q v /\
 lin3e626_kind.suffix (lin3e626_kind.nextKind s rho) (lin3e626_kind.nextSize s p q rho)=den Rw 0inf.
Lemma tail_h sk pk q rho v Rw : rho<4 -> lin3e626_kind.payBand pk q v ->
 lin3e626_kind.suffix (lin3e626_kind.nextKind sk rho) (lin3e626_kind.nextSize sk pk q rho)=den Rw 0inf -> tailH q Rw.
Proof. intros A B C. exists sk,pk,rho,v. exact (conj A (conj B C)). Qed.
