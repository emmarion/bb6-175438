From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e91_sweep lin3e197_guard lin3e84_seq lin3e606_offset lin3e91_chain lin3e606_gate lin3e106_ev lin3e106_link lin3e72_join lin3e76_stop lin3e72_ind.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma next_finite bare t a :
 nextMark bare t a=nextMark bare (t mod 4) (a mod 4).
Proof. unfold nextMark. f_equal. destruct bare;lia. Qed.
Lemma odd_offset m : Nat.odd m=true -> (tAS m mod 4=3)%Z.
Proof.
 intro O. assert (E:Nat.even m=false) by (unfold Nat.odd in O;now apply Bool.negb_true_iff).
 destruct (n_ev m O) as [Hm He]. rewrite (tAS_oddm m E).
 exact (tA_mod4 (S m) (seqL m) Hm He (memo_seq_closed m) _ (FbStop_real m 0%N E)).
Qed.
Lemma marker_residue m c gd :
 (Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m))%Z ->
 nextMark false (Z.of_N c) (tAS m)=gd mod 4.
Proof. intro H. pose proof (level_offset m). unfold aO in H. rewrite N2Z.inj_add in H. change (Z.of_N (4+3*1)) with 7%Z in H. unfold nextMark. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by lia. lia. Qed.
Lemma frozen_residue m q t a gd :
 (Z.of_N a=t-4*Z.of_nat q-6)%Z ->
 (Z.of_nat gd=minGap m+(Z.of_N a-thrD m))%Z ->
 nextMark true t (tAS m)=gd mod 4.
Proof. intros H J. pose proof (level_offset m). unfold nextMark. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by lia. lia. Qed.
