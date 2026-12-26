From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e628_ratio lin3e626_kind lin3e292_end lin3e292_choose lin3e366_train lin3e233_train lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition evenKind s :=
 match s with DeathTrain=>FrozenV | PlainB=>DeathTrain | FrozenV=>PlainB | _=>s end.
Definition evenWidth s p q := p+q+match s with DeathTrain=>3 | _=>1 end.
Definition evenReady s p q :=
 (match s with Swept _=>False | _=>True end) /\ 20<=p /\ p+6<=q<=2*p.
Definition widthBudget s p q n := stableSize s p q /\ p+6+n<=q.
Lemma even_scale C : PEof (Pnx C)=2*S (Pnx C)+2.
Proof. unfold PEof;lia. Qed.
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
