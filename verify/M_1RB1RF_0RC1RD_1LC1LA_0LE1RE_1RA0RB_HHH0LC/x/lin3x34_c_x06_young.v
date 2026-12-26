From BusyCoq Require TM.
From L3 Require lin3e111_conv lin3e227_above lin3e500_amount lin3e506_cycle lin3e506_move lin3e508_gate lin3e509_merge lin3e514_shift lin3e525_young lin3e577_tick lin3e9_ret lin3h07_young lin3x21_open.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e224_rear lin3e226_train.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
From L3 Require Import lin3e197_span lin3e216_room lin3e137_cnt lin3e221_loop lin3e227_relay lin3e226_exit lin3e226_space lin3e227_start lin3e231_rear lin3b2_rle lin3e25_body lin3e20_zone lin3e93_sweep lin3e494_front lin3e492_quick lin3e225_contact lin3e360_open lin3e223_place lin3i26_tests.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma young_tests ka : lin3x21_open.openTest ka=true -> next_test_at ka 25 6 6=true /\ next_test_at ka 33 8 6=true.
Proof.
 intro H. unfold lin3x21_open.openTest in H. apply Bool.andb_true_iff in H. destruct H as [_ H]. apply Bool.andb_true_iff in H. exact H.
Qed.
Lemma stripe_gate_open ka : 20<=ka<=166 /\ lin3x21_open.openTest ka=true -> lin3e506_move.stripeGate ka 17 2.
Proof.
 intro K. unfold lin3e506_move.stripeGate,lin3e506_cycle.lowerCycle,lin3e506_cycle.lowerPair. cbv zeta.
 split;[apply lin3e508_gate.uniform_trail;lia|]. split.
 - split;[split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia|].
   split;[apply lin3e508_gate.uniform_trail;lia|]. split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia.
 - exists 6. split;[apply open_width;lia|exact (proj1 (young_tests ka (proj2 K)))].
Qed.
Lemma stripe_gate_zero ka : 20<=ka<=166 /\ lin3x21_open.openTest ka=true -> lin3e506_move.stripeGate ka 25 4.
Proof.
 intro K. unfold lin3e506_move.stripeGate,lin3e506_cycle.lowerCycle,lin3e506_cycle.lowerPair. cbv zeta.
 split;[apply lin3e508_gate.uniform_trail;lia|]. split.
 - split;[split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia|].
   split;[apply lin3e508_gate.uniform_trail;lia|]. split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia.
 - exists 6. split;[apply open_width;lia|exact (proj2 (young_tests ka (proj2 K)))].
Qed.
Lemma count_room n Q : 20<=level n<=166 -> Q<=1 -> 17+8*Q+24<=cntA (S n) false.
Proof.
 intros K H. pose proof (kL_ge (S n)). unfold cntA. unfold level in *. destruct (Nat.even (S n));lia.
Qed.
Theorem up_zero n Fb R z z' c :
 let ka:=level n in 20<=ka<=166 /\ lin3x21_open.openTest ka=true ->
 lin3h07_young.freeAtT n Fb R 0 z c -> lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z z' ->
 exists dst, c -[tm]->+ dst /\ lin3h07_young.freeAtT n Fb R 1 z' dst.
Proof.
 intros ka K H T. unfold lin3h07_young.freeAtT in *. fold ka in H |- *.
 assert (D:0<lin3h07_young.first_dateT ka)
   by (apply Nat.nle_gt;rewrite lin3h07_young.correct_dateT;lia).
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 destruct (lin3e525_young.young_move n Fb c 17 2 z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) ltac:(pose proof (count_room n 0 (proj1 K) ltac:(lia));lia) (stripe_gate_zero ka K) H
    (fun X=>ltac:(pose proof (T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 change (17+8*1) with 25. change (2+2*1) with 4.
 destruct (1 <? lin3h07_young.first_dateT ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 exact (lin3h07_young.mature_atT n Fb 1 _ dst ltac:(fold ka;lia) J ltac:(fold ka;lia) A B).
Qed.
Theorem start_young n Fb b y r u x :
 let ka:=level n in
 let left:=highLeft (from_index (S n) Fb 25) (stripe ka 23 4) (bigToken u x) in
 20<=ka<=166 /\ lin3x21_open.openTest ka=true -> carryData ka 17 2 u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> lin3e25_body.Fin r ->
 exists Rt dst, tailAt n b r=den Rt 0inf /\ stackExit n left y b r -[tm]->+ dst /\
 lin3h07_young.freeAtT n Fb Rt 0 (zStart ka y) dst.
Proof.
 intros ka left K C Y R.
 assert (D0:2*(2+2)+5<=17 /\ 17+6<=12*ka) by lia.
 pose proof (proj1 (lin3e500_amount.amount_from_child ka 17 2 u x ltac:(lia) D0 C)) as U.
 rewrite <-(lin3e500_amount.saved_exact ka 17 2 u x ltac:(lia) D0 C) in U.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold lin3e226_space.exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 destruct (lin3e231_rear.saved_exact n y b r R) as (Rt & Tl & Z0). fold ka in Z0.
 assert (GE:ge2 [bigToken u x]).
 { constructor;[|constructor]. clear - U. pose proof (lin3e111_conv.p4_pos (upperP ka)). lia. }
 destruct (lin3e514_shift.shift_return n Fb 17 2 u x [bigToken u x] y
    (lin3e197_span.behind (exitSize n) b r) (denZ (upperP ka) (zStart ka y) Rt)
    ltac:(fold ka;lia) ltac:(lia) ltac:(fold ka;lia) ltac:(pose proof (count_room n 0 (proj1 K) ltac:(lia));lia)
    (stripe_gate_open ka K) C G GE) as (A & s & m & S1 & S2 & Run).
 { rewrite <-Z0. unfold lin3e227_above.savedRear. cbn [lin3e9_ret.gapsR]. reflexivity. }
 exists Rt. eexists. split;[exact Tl|]. split;[exact Run|].
 unfold lin3h07_young.freeAtT. fold ka.
 assert (D:0<lin3h07_young.first_dateT ka)
   by (apply Nat.nle_gt;rewrite lin3h07_young.correct_dateT;lia).
 rewrite (proj2 (Nat.ltb_lt _ _) D).
 split;[exact A|]. exists s,m. exact (conj S1 (conj S2 eq_refl)).
Qed.
