From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e233_train lin3e366_train lin3e292_choose lin3e292_end lin3e626_kind.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition slack s :=
 match s with FrozenV=>6 | PlainB=>4 | _=>2 end.
Definition stableSize s p q :=
 (match s with Swept _=>False | _=>True end) /\
 20<=p /\ p+6<=q /\ q+slack s<=3*p.
Definition growChild q := 4*q+5.
Lemma child_growth P :
 S (Pnx (Pnx P))=growChild (S (Pnx P)).
Proof. unfold Pnx,growChild. lia. Qed.
Theorem size_closed s p q rho :
 stableSize s p q ->
 stableSize (nextKind s rho) (nextSize s p q rho) (growChild q).
Proof.
 unfold stableSize,growChild. destruct s;[tauto| | |];
 destruct (Nat.even rho) eqn:E;unfold nextKind,nextSize;rewrite ?E;
 cbn [negb slack]; unfold sizeAt,extent,heightAt,widthAt,sizeD,z3;cbv iota;intuition lia.
Qed.
