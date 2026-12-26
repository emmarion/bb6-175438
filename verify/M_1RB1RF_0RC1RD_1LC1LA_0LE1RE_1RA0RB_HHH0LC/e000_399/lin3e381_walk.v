From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e223_place lin3e221_loop lin3e228_capacity lin3e229_facts lin3e38_up lin3e137_cnt lin3e369_depth lin3e368_origin lin3e230_cross lin3e235_refresh lin3e20_asc lin3e20_zone lin3e9_ret lin3e230_loop lin3e38_fin lin3e34_tr lin3e25_body lin3e36_res lin3e224_rear lin3r_round lin3r_rules lin3e236_back lin3e368_opening lin3e236_fresh lin3e235_gaps lin3e236_deposit lin3e375_walk lin3e243_place lin3e245_cross lin3e250_gaps lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e381_forms.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem rejoin_rows n irr k i t l st u x Bs a y r d' zs s m Us :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 let d:=balanceAt ka i t in let rs:=rebuilt ka d st in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 2*fourMore k<=cntA (S n) irr -> window ka i t 2 ->
 Aligned ka i t st -> lin3e229_facts.fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs ->
 labels3 ka d' zs s m Us -> ge2 Us -> a=bigToken s m -> 2<=y ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z -> Fin r ->
 length rs=length (rsOf st) /\
 exists Rt dst, tailRows (branch n) r=den Rt 0inf /\
 formRows (branch n) (ls (ls (relayLeft ka 0 0 i t left) (btoks Bs)) (btoks Us)) y r -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l
   (runsZ (front3 ka) (zone3 ka (reset3 ka d' zs (N.of_nat y))) Rt)
   [root ka 0 0 0] [freshL rs (N.to_nat a)] dst.
Proof.
 intros ka left d rs I0 Id J W Al Fit C L T0 L' T' EqA Y Space R.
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
 destruct (both_forms (branch n) y (relayLeft ka 0 0 i t left) Bs Us r Y R) as (Rt & R0 & extra & v & Saved & GE & V & H & Eq).
 assert (U:ge2 (extra++Us++Bs)).
 { apply Forall_app. split;[exact GE|]. apply Forall_app. exact (conj T' T0). }
 pose proof (gaps_reset3 _ _ _ _ _ _ (N.of_nat y) Rt L') as Rear.
 rewrite <-EqA in Rear.
 pose proof (gaps_reset _ _ _ _ _ _ a
   (runsZ (front3 ka) (zone3 ka (reset3 ka d' zs (N.of_nat y))) Rt) L) as Gap.
 unfold denZ in Rear. rewrite <-Rear,<-H,<-!lin3e9_ret.gapsR_app in Gap.
 destruct (lift_walk n irr k _ (nextEight i) (twoExtra t) l R0 u x v (extra++Us++Bs) _
    I0 ltac:(unfold relayIndex in Id;unfold nextEight;lia) J F (le_n _) (proj1 C1) T C V U Gap)
    as (dst & Run & Next).
 split;[exact Len|]. exists Rt,dst. split;[exact Saved|]. rewrite Eq.
 unfold rs,d. rewrite <-as_fresh.
 exact (conj Run (conj (conj (proj1 Aligned') (conj I I)) (conj Aligned' Next))).
Qed.
