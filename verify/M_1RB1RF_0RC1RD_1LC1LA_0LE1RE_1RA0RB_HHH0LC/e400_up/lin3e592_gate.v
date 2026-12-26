From L3 Require lin3e270_range lin3e580_sound lin3e581_prices lin3e581_range lin3e584_row lin3e591_adjust lin3e591_tests lin3e592_base lin3e592_last lin3e592_limit lin3e592_room lin3e592_seed lin3e592_space lin3e93_sweep lin3e9_inv lin3s7_blk.
From Coq Require Import NArith ZArith Arith Lia List.
From L3 Require Import lin3e584_row lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_base lin3e591_tests lin3e592_limit lin3e592_room lin3s7_blk lin3e9_inv lin3e591_adjust lin3e592_seed lin3e270_range lin3e581_range lin3e592_space lin3e581_prices lin3e580_sound lin3e592_last lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Lemma child_last k z u y h :
 Z.of_N y=correctedHit k z u -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct (child_suffix k z u) as [R|R];[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;exact R. }
 pose proof (N.div_mod y 64 ltac:(lia)) as V.
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Lemma child_words k z u y :
 let h:=testWidth k z u in let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 (lock z u<=k)%nat -> Z.of_N y=correctedHit k z u -> 8*y<M -> 2<=y ->
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros h M a H E U L.
 assert (D:Z.of_N M=mZ h) by apply powN.
 assert (B:a+2*y+2=M) by (unfold a;lia).
 fold h in D. split.
 - apply (child_word k z u _ 5 24 1 0 H (or_introl (conj eq_refl eq_refl)) ltac:(lia) eq_refl).
   fold h. lia.
 - split.
   + apply (child_word k z u _ (-10) (-40) (-2) 1 H
       (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
   + apply (child_word k z u _ (-10) (-44) (-2) 1 H
       (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
Qed.
Theorem early_child k z u :
 (lock z u<=k)%nat -> childCert k z u.
Proof.
 intro H. set (i:=rowIndex z). set (h:=testWidth k z u).
 exists h,h,0%nat. split;[exact (proj1 (test_room k z u H))|].
 set (y:=Z.to_N (correctedHit k z u)).
 destruct (hit_size k z u H) as [L U]. fold i h in L,U.
 assert (E:Z.of_N y=correctedHit k z u) by (unfold y;rewrite Z2N.id;lia).
 assert (B:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite p4_eq in U. fold (mZ h) in U.
 rewrite Z.mod_small by lia. fold y.
 assert (T:8*y<4^N.of_nat (S h)) by lia.
 destruct (child_last k z u y h E T) as [A D].
 destruct (child_words k z u y H E T ltac:(lia)) as (F & G & J).
 destruct (width_margin k z u H) as ([W R] & V & _).
 fold h i in W,R,V.
 assert (Q:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 change (allGate (childN k i) h h 0 y=true).
 apply (both_prices (childN k i) h h y);try assumption;unfold childN in *;lia.
Qed.
