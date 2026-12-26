From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e223_place lin3e221_loop lin3e228_capacity lin3e229_facts lin3e38_up lin3e137_cnt lin3e369_depth lin3e368_origin lin3e227_above lin3e230_cross lin3e235_refresh lin3e20_asc lin3e9_ret lin3e230_loop lin3e38_fin lin3e34_tr lin3e25_body lin3e36_res lin3e224_rear lin3r_round lin3r_rules lin3e236_back lin3e236_fresh lin3e235_gaps lin3e375_walk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leaving l Bs a y r :=
 lin3w_wipe.CHr (ls (ls l (btoks Bs)) (btoks [a])) [2;y] [Tp] r.
Lemma exit_any y l Bs a r : Fin r ->
 exists Rt R0, savedRear y r=den Rt 0inf /\
 gapsR [N.of_nat y;a] ([S0]^^(N.to_nat (2-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (a-2)) *> den Rt 0inf /\
 leaving l Bs a y r=Walk l ([N.of_nat y;a]++Bs) 2 R0.
Proof.
 intro H.
 assert (B:Fin (savedRear y r)).
 { unfold savedRear. apply Fin_app. apply Fin_pow. apply Fin_app. exact H. }
 destruct B as (Rt & U). destruct H as (R0 & V).
 exists Rt,R0. split;[exact U|]. split.
 - rewrite <-U,<-V. unfold savedRear. cbn [gapsR].
   replace (N.to_nat (N.of_nat y-2)) with (y-2) by lia. reflexivity.
 - unfold leaving,Walk,lin3w_wipe.CHr. rewrite <-V,btoks_app.
   change (btoks [N.of_nat y;a]) with [2;N.to_nat (N.of_nat y);2;N.to_nat a].
   rewrite Nat2N.id. reflexivity.
Qed.
Theorem rejoin_both n irr k i t l st u x Bs a y r :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 let d:=balanceAt ka i t in let rs:=rebuilt ka d st in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 2*fourMore k<=cntA (S n) irr -> window ka i t 2 ->
 Aligned ka i t st -> lin3e229_facts.fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> (2<=a)%N -> 2<=y ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z -> Fin r ->
 length rs=length (rsOf st) /\
 exists Rt dst, savedRear y r=den Rt 0inf /\
 leaving (relayLeft ka 0 0 i t left) Bs a y r -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l Rt
   [root ka 0 0 0] [freshL rs (N.to_nat a)] dst.
Proof.
 intros ka left d rs I0 Id J W Al Fit C L T0 A Y Space R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_both _ _ _ _ _ _ I0 Id W) as F.
 pose proof (window_checks ka i t 2 K W) as Checks.
 pose proof (Checks 0 ltac:(lia)) as (G & _). rewrite !Nat.add_0_r in G.
 assert (C1:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (Checks 1 ltac:(lia)). }
 assert (T:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { unfold nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (Checks 2 ltac:(lia))). }
 destruct (refresh_ok ka i t st a K G C1 Al Fit Space) as (Aligned' & Len & _).
 destruct (exit_any y (relayLeft ka 0 0 i t left) Bs a r R) as (Rt & R0 & Saved & H & Eq).
 assert (U:ge2 ([N.of_nat y;a]++Bs)) by (constructor;[lia|constructor;assumption]).
 pose proof (gaps_reset _ _ _ _ _ _ a Rt L) as Gap.
 rewrite <-H, <-lin3e9_ret.gapsR_app in Gap.
 destruct (lift_walk n irr k _ (nextEight i) (twoExtra t) l R0 u x 2 ([N.of_nat y;a]++Bs) _
    I0 ltac:(unfold relayIndex in Id;unfold nextEight;lia) J F (le_n _) (proj1 C1) T C (N.le_refl _) U Gap)
    as (dst & Run & Next).
 split;[exact Len|]. exists Rt,dst. split;[exact Saved|]. rewrite Eq.
 unfold rs,d. rewrite <-as_fresh.
 exact (conj Run (conj (conj (proj1 Aligned') (conj I I)) (conj Aligned' Next))).
Qed.
