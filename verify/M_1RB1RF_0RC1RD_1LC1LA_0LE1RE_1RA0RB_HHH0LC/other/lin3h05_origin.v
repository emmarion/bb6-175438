From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e96_ind lin3e36_resK lin3e137_cnt lin3e223_place.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e221_loop lin3e223_cycle lin3e224_class lin3e224_margin lin3e227_relay lin3e368_origin lin3e369_relay lin3e502_date lin3e525_young lin3e525_bridge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition pairsO (o:bool) Q := 18-2*origin o+4*Q.
Definition indexO (o:bool) Q := 20-3*origin o+8*Q.
Definition countO (o:bool) Q := 3-origin o+2*Q.
Definition first_dateO (o:bool) ka := (2*origin o+(ka-12))/8.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o n Q :=
 2*pairsO o (S Q)<=cntA (S n) o /\
 margin (level n) (indexO o Q+8*2) (countO o Q+2*2).
Definition matureO o n Fb Q r c :=
 RelayAt n o (pairsO o Q) (indexO o Q) (countO o Q) (Lres (S n) Fb) r c.
Definition freeAtO o n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_dateO o ka then young n Fb (indexO o Q) (countO o Q) r c
 else matureO o n Fb Q r c.
Lemma pairs_regular Q : pairsO false Q=18+4*Q. Proof. reflexivity. Qed.
Lemma index_regular Q : indexO false Q=20+8*Q. Proof. reflexivity. Qed.
Lemma count_regular Q : countO false Q=3+2*Q. Proof. reflexivity. Qed.
Lemma first_regular ka : first_dateO false ka=first_date ka. Proof. reflexivity. Qed.
Lemma mature_regular n Fb Q r c : matureO false n Fb Q r c=mature n Fb Q r c.
Proof. unfold matureO,mature. rewrite pairs_regular,index_regular,count_regular. reflexivity. Qed.
Lemma free_regular n Fb R Q z c : freeAtO false n Fb R Q z c=freeAt n Fb R Q z c.
Proof.
 unfold freeAtO,freeAt. cbv zeta. rewrite first_regular,index_regular,count_regular,mature_regular.
 reflexivity.
Qed.
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma on_line o Q : indexO o Q=8+origin o+4*countO o Q.
Proof. unfold indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 pairsO o (S Q)=fourMore (pairsO o Q) /\ indexO o (S Q)=nextEight (indexO o Q) /\
 countO o (S Q)=twoExtra (countO o Q).
Proof. unfold pairsO,indexO,countO,fourMore,nextEight,twoExtra. destruct o;cbn [origin];lia. Qed.
Lemma correct_dateO o ka Q : first_dateO o ka<=Q <-> ka+2*origin o<=19+8*Q \/ ka<=12 /\ 2*origin o<8*S Q.
Proof.
 unfold first_dateO. pose proof (Nat.div_mod (2*origin o+(ka-12)) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (2*origin o+(ka-12)) 8 ltac:(lia)). destruct o;cbn [origin] in *;lia.
Qed.
Lemma current_rangeO o ka Q : first_dateO o ka<=Q -> largeExp ka (indexO o Q) (countO o Q).
Proof. rewrite correct_dateO. unfold largeExp,indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma free_mature o n Fb R Q z c : first_dateO o (level n)<=Q ->
 freeAtO o n Fb R Q z c=matureO o n Fb Q (denZ (upperP (level n)) z R) c.
Proof. intro H. unfold freeAtO. rewrite (proj2 (Nat.ltb_ge _ _) H). reflexivity. Qed.
Theorem mature_step o n Fb Q nn z z' Rt c :
 let ka:=level n in
 2*pairsO o (S Q)<=cntA (S n) o -> fitsK ka nn -> pairBase ka o (pairsO o Q)+10<=nn ->
 gates ka (indexO o (S (S Q))) (countO o (S (S Q))) ->
 upperStep ka (indexO o Q) (countO o Q) z z' ->
 matureO o n Fb Q (denZ (upperP ka) z Rt) c ->
 exists dst, c -[tm]->+ dst /\ matureO o n Fb (S Q) (denZ (upperP ka) z' Rt) dst.
Proof.
 intros ka J F Y G U M. unfold matureO in *.
 destruct (next_date o Q) as (E1 & E2 & E3). destruct (next_date o (S Q)) as (_ & E4 & E5).
 rewrite E1 in J |- *. rewrite E2 in E4 |- *. rewrite E3 in E5 |- *. rewrite E4,E5 in G.
 destruct (relay_both n o _ _ _ nn _ z z' Rt c J F Y G U M) as (mid & dst & w & _ & P & P2 & Next).
 exists dst. exact (conj (progress_trans _ _ _ _ P P2) Next).
Qed.
