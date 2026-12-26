From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Definition wideEnough P q :=
 128<=P /\ 64<=q /\ q+(2*P+2)<=limit (2*P+1).
Lemma wider P q :
 q<=limit P+3 -> 128<=P -> 64<=q -> wideEnough P q.
Proof.
 intros G H L. unfold wideEnough,limit in *. rewrite Nat.pow_2_r in G|-*. repeat split;nia.
Qed.
Lemma upper_cost P q :
 wideEnough P q ->
 (BQ q<=p4 (2*P+1)<=p4 (Pnx P))%Z /\
 q+(2*P+2)<=limit (Pnx P).
Proof.
 intros (L & Q & D).
 split;[split|].
 - apply small_cost;[lia|unfold limit in D;lia].
 - rewrite !p4_eq. apply Z.pow_le_mono_r;unfold Pnx;lia.
 - unfold limit,Pnx in *. rewrite Nat.pow_2_r in D|-*. nia.
Qed.
Lemma frozen_train P q s :
 wideEnough P q -> margin 10 (p4 (Pnx P)) KE 0 q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin 10 (p4 (Pnx P)) KE 0 (q+(2*P+2)) 2 u.
Proof.
 intros D H. destruct (upper_cost _ _ D) as ([A B] & C).
 destruct D as (L & Q & _).
 set (j:=2*P+1). assert (J:j<=Pnx P) by (unfold j,Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker 10 _ KE 0 q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six 10 (Pnx P) KE 0 j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j;lia) V).
Qed.
