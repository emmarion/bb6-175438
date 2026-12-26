From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e19_head lin3e28_cert lin3e492_words.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma runB n t : rpu 1 (repeat pB n++t)=repeat pB n++rpu 1 t.
Proof.
 induction n;[reflexivity|].
 change (pB::rpu 1 (repeat pB n++t)=pB::(repeat pB n++rpu 1 t)).
 now rewrite IHn.
Qed.
Lemma turn3 n :
 forall c, Tv (wrW n)+c+7<=4^N.of_nat (S (n+44)) -> w3B c (ymW n)=true.
Proof.
 intros c H.
 change (andb (okb (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))
   (Tv (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp]))+c+7 <=?
      4^N.of_nat (S (length (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))))=true).
 rewrite runB,<-app_assoc.
 change (andb (okb (wrW n)) (Tv (wrW n)+c+7<=?4^N.of_nat (S (length (wrW n))))=true).
 rewrite wr_len,wr_ok. exact (proj2 (N.leb_le _ _) H).
Qed.
Definition modulus n := 1237940039285380274899124224*4^N.of_nat n.
Definition number n := Tv (ymW n)+1.
Lemma power_scale n : 1<=4^N.of_nat n.
Proof. induction n;[reflexivity|]. rewrite Nat2N.inj_succ,N.pow_succ_r'. lia. Qed.
Lemma modulus_power n : 4^N.of_nat (S (n+44))=modulus n.
Proof.
 replace (S (n+44)) with (45+n)%nat by lia.
 rewrite Nat2N.inj_add,N.pow_add_r. reflexivity.
Qed.
Lemma number_eq n : 15*number n=2362014877512708705485075+120892581961462917470617600*4^N.of_nat n.
Proof. unfold number. pose proof (ym_val n). lia. Qed.
Lemma number_bound n : 1<=number n /\ 2*number n+2<modulus n.
Proof. unfold modulus. pose proof (number_eq n). pose proof (power_scale n). lia. Qed.
Lemma ending n : number n mod 256=189.
Proof.
 pose proof (number_eq n) as E.
 assert (T:15*number n=15*189+256*(9226620615284018380790+472236648286964521369600*4^N.of_nat n)) by lia.
 pose proof (N.div_mod (number n) 256 ltac:(lia)).
 pose proof (N.mod_lt (number n) 256 ltac:(lia)). lia.
Qed.
