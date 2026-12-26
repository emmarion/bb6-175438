From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e233_train lin3e366_train lin3e292_choose lin3e292_end lin3i14_e626_kind.
Import ListNotations.
From L3 Require Import lin3e628_ratio.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem size_closed s p q rho :
 stableSize s p q ->
 stableSize (nextKind s rho) (nextSize s p q rho) (growChild q).
Proof.
 unfold stableSize,growChild. destruct s;[tauto| | |];
 destruct (Nat.even rho) eqn:E;unfold nextKind,nextSize;rewrite ?E;
 cbn [negb slack]; unfold sizeAt,extent,heightAt,widthAt,sizeD,z3;cbv iota;intuition lia.
Qed.
