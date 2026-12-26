From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e628_ratio lin3i14_e626_kind lin3e292_end lin3e292_choose lin3e366_train lin3e233_train.
Import ListNotations.
From L3 Require Import lin3e631_shape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem alternate_size s p q rho n :
 let a:=nextKind s rho in let b:=nextSize s p q rho in let e:=2*q+2 in
 let k:=evenKind a in let w:=evenWidth a b e in
 widthBudget s p q (S n) ->
 evenReady a b e /\ widthBudget k w (growChild q) n /\
 (growChild q+p=q+w+1 \/ growChild q+p+1=q+w).
Proof.
 unfold widthBudget,stableSize,evenReady,growChild,evenKind,evenWidth.
 destruct s;[intros;tauto| | |];
 destruct (Nat.even rho) eqn:E;unfold nextKind,nextSize;rewrite ?E;
 cbn [negb slack];unfold sizeAt,extent,heightAt,widthAt,sizeD,z3;cbv iota;intuition lia.
Qed.
