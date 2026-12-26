From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e259_block.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma times_four Q m :
 Nat.divide (4*m) (Q+1) <-> fullAt Q=true /\ Nat.divide m (Q/4+1).
Proof.
 unfold fullAt,clockAt. rewrite Nat.eqb_eq.
 pose proof (Nat.div_mod Q 4 ltac:(lia)). pose proof (Nat.mod_upper_bound Q 4 ltac:(lia)).
 split.
 - intros [k E]. replace (k*(4*m)) with (4*(k*m)) in E by ring.
   split;[lia|exists k;lia].
 - intros [E [k F]]. exists k. replace (k*(4*m)) with (4*(k*m)) by ring. lia.
Qed.
Lemma created_period ds e Q :
 extra ds e created Q=[e] <-> Nat.divide (4^length ds) (Q+1).
Proof.
 revert Q. induction ds as [|d ds IH];intro Q.
 - split;[intro;exists (Q+1);change (Q+1=(Q+1)*1);lia|reflexivity].
 - change (length (d::ds)) with (S (length ds)). rewrite Nat.pow_succ_r,times_four by lia.
   cbn [extra older]. unfold upperTime. cbn [omitted]. rewrite Nat.sub_0_r.
   destruct (fullAt Q);[rewrite IH;tauto|split;[discriminate|intros [H _];discriminate]].
Qed.
Theorem growth_period d f ds e A skipped Q :
 16*skipped<=Q ->
 (extra (d::f::ds) e (established A 1 skipped) Q=[e] <->
   Nat.divide (4^length (d::f::ds)) (Q-16*skipped+1)).
Proof.
 intro H. set (R:=Q-16*skipped).
 assert (E:Q=R+skipped*4*4) by (unfold R;lia).
 assert (D:Q/4=R/4+skipped*4).
 { rewrite E,Nat.div_add by lia. reflexivity. }
 assert (T:fullAt Q=fullAt R).
 { unfold fullAt,clockAt. rewrite E,Nat.mod_add by lia. reflexivity. }
 assert (T':fullAt (Q/4)=fullAt (R/4)).
 { unfold fullAt,clockAt. rewrite D,Nat.mod_add by lia. reflexivity. }
 assert (Z0:Q/4/4-skipped=R/4/4).
 { rewrite D,Nat.div_add by lia. lia. }
 change (4^length (d::f::ds)) with (4*(4*4^length ds)).
 rewrite !times_four.
 cbn [extra older]. unfold upperTime. cbn [omitted]. rewrite Nat.sub_0_r,T,T',Z0.
 destruct (fullAt R), (fullAt (R/4));try solve [split;[discriminate|intros [U V];congruence]].
 - rewrite created_period. tauto.
 - split;[discriminate|intros [_ [U _]];discriminate].
Qed.
Definition firstTime h b := 16*b+4^h-1.
Definition boundaryChunk h b A := 2*pairsAt A (firstTime h b).
Theorem first_growth d f ds e A b :
 let tower:=d::f::ds in let h:=length tower in let mode:=established A 1 b in
 extra tower e mode (firstTime h b)=[e] /\
 (forall Q,16*b<=Q<firstTime h b -> extra tower e mode Q=[]) /\
 boundaryChunk h b A+8=16*A+128*b+8*4^h.
Proof.
 intros tower h mode. assert (P:0<4^h) by (pose proof (Nat.pow_nonzero 4 h ltac:(lia));lia).
 split.
 - apply (proj2 (growth_period d f ds e A b (firstTime h b) ltac:(unfold firstTime;lia))).
   exists 1. fold tower h. unfold firstTime. lia.
 - split.
   + intros Q J. destruct (extra_cases tower e mode Q) as [E|E];[exact E|].
     destruct (proj1 (growth_period d f ds e A b Q (proj1 J)) E) as [k K].
     fold tower h in K. unfold firstTime in J. destruct k;nia.
   + unfold boundaryChunk,pairsAt,firstTime. lia.
Qed.
