From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e406_eval lin3e197_guard lin3e91_chain lin3e84_seq lin3e22_chk lin3e23_end lin3e35_kap lin3e56_memo lin3e72_ind lin3e65_const lin3b1_jump.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ev_four p x : EvEK p x mod 4=0.
Proof.
 assert (H:exists t,16^Z.of_nat p=15*t+1).
 { induction p as [|p (t & T)].
   - exists 0. reflexivity.
   - exists (16*t+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r,T by lia. lia. }
 destruct H as [t H]. unfold EvEK. rewrite H. lia.
Qed.
Lemma size_mod i : (2<=i)%nat ->
 (1<=P0K i)%nat /\ Z.of_nat (P0K i) mod 4=3.
Proof.
 intro H. unfold P0K,lK. replace (i-1)%nat with (S (i-2)) by lia.
 cbn [LpN]. lia.
Qed.
Lemma lp_one p : (1<=p)%nat -> Z.of_N (LpN p) mod 4=1.
Proof. destruct p;[lia|]. cbn [LpN]. lia. Qed.
Lemma level_offset m :
 (minGap m-thrD m) mod 4=(3-tAS m) mod 4.
Proof.
 destruct (size_mod (S (S m)+2) ltac:(lia)) as [P A].
 pose proof (lp_one _ P) as L.
 rewrite minimum by lia. unfold thrD,cFS. rewrite roomNeed_eq.
 pose proof (ev_four (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))) as V.
 remember (lp (seqL (S m))) as y eqn:E. rewrite lp_S in E.
 rewrite aL_S. lia.
Qed.
