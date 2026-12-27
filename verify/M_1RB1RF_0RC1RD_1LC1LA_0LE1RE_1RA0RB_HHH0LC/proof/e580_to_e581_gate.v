(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e267_to_e581_range e424_to_e581_prices e581_middle_to_words.
Unset Lia Cache. Unset Nia Cache.

Module lin3e580_digit.
Import lin3e35_kap lin3e269_low lin3e267_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition suffixHit i : Z :=
 match i with O=>19%Z | 1=>27%Z | 2=>43%Z | _=>11%Z end.
Lemma target_digit k i : ((5*target k i+19) mod 64=suffixHit i)%Z.
Proof.
 destruct i as [|[|[|i]]].
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (100*(5*Z.of_N (lK k)+2))).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (1000*(5*Z.of_N (lK k)+2)+3)).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (10000*(5*Z.of_N (lK k)+2)+34)).
   + left;lia.
   + ring.
 - destruct (target_suffix k (S (S (S i))) ltac:(lia)) as [v V].
   rewrite V. symmetry. apply (Z.mod_unique _ _ (5*v+2));[left;cbn;lia|cbn [suffixHit];ring].
Qed.
End lin3e580_digit.

Module lin3e581_gate.
Import lin3e9_inv lin3e270_range lin3e580_digit lin3e580_sound lin3e581_range lin3e581_words lin3e581_prices.
Local Open Scope Z_scope. Local Open Scope nat_scope. Local Open Scope N_scope.
Lemma bill_last k i y h :
 (2<=i)%nat -> Z.of_N y=bill k i -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros I0 E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct i as [|[|[|i]]];try lia;[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;apply target_digit. }
 pose proof (N.div_mod y 64 ltac:(lia)) as V.
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Local Opaque childN childH bill.
Theorem bill_gate k i :
 (6<=k)%nat -> (2<=i)%nat ->
 let h:=childH k i in
 allGate (childN k i) h h 0 (Z.to_N (bill k i mod mZ h))=true.
Proof.
 intros K I0 h. set (y:=Z.to_N (bill k i)).
 assert (E:Z.of_N y=bill k i).
 { unfold y. rewrite Z2N.id;[reflexivity|pose proof (bill_lower k i ltac:(lia));lia]. }
 destruct (bill_size k i y ltac:(lia) E) as ([H C] & N0 & B & L & U).
 fold h in H,C,B,U.
 destruct (bill_last k i y h I0 E U) as [A D].
 destruct (bill_words k i y K I0 E) as (G & F & G2).
 assert (M:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite Z.mod_small by lia.
 exact (both_prices (childN k i) h h y ltac:(clear - H h;lia) H N0 ltac:(clear - C h;lia) B L U A D G F G2).
Qed.
End lin3e581_gate.
