From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e137_cnt lin3e203_ret lin3e221_loop lin3e223_cycle lin3e224_rear lin3e227_relay lin3e228_loop lin3e230_loop lin3e233_mark lin3e233_train lin3e277_rows lin3e279_rows lin3e280_gap lin3e359_return lin3e366_train lin3e368_origin lin3e369_depth lin3e369_relay lin3e36_res lin3e373_lift lin3e401_scale lin3e422_light lin3e422_rows lin3e93_sweep lin3e96_ind lin3r_rules.
From L3 Require Import lin3e233_mark lin3e233_train.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e224_rear lin3e230_loop lin3e279_rows lin3e137_cnt lin3e280_gap lin3e36_res lin3e221_loop lin3e96_ind lin3e366_train lin3e401_scale lin3e359_return lin3e203_ret lin3e369_relay lin3e223_cycle lin3e368_origin lin3e369_depth lin3e373_lift lin3e228_loop lin3e422_rows lin3e422_light lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque stopped_rows rebuild lin3e409_rows.height balanceAt.
Theorem priced_lift n irr k i t l ds ss r Rt e b p c :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i -> 2*fourMore k<=cntA (S n) irr ->
 window ka i t 2 ->
 scales3 (child_size ds) (e-2) ->
 far_scale (sizeD (child_size ds) (e-2)) p ->
 (power e<=Z.of_nat b<=p4 (z3 (child_size ds) (e-2)))%Z ->
 b mod 4=1 ->
 mk6 *> trainE e b (farS (FarO (S (S p))))=den Rt 0inf ->
 light_rows ds ss r ->
 (exists s m, carryData ka (nextEight i) (twoExtra t) s m /\
    stopped_rows ds ss r s m (relayLeft ka 0 0 i t left) Rt c) ->
 exists R v dst, priced_train ds e p v R /\ c -[tm]->+ dst /\
 RelayAt n irr (fourMore k) (nextEight i) (twoExtra t) l
   (den (rebuild ds ss r (N.of_nat v) R) 0inf) dst.
Proof.
 intros ka left I J L W Scale Size B One E Light (s & m & C & T).
 destruct (priced_rebuild _ _ _ _ _ _ _ _ _ _ _ Scale Size B One E Light T)
   as (R & Bs & v & Paid & Ge & Move & Gap).
 pose proof (proj1 Paid) as (F & V & _). rewrite <-F in Gap.
 pose proof (window_both _ _ _ _ _ _ I J W) as Fits.
 pose proof (window_checks ka i t 2 ltac:(unfold ka,level;lia) W) as Checks.
 assert (A:gates ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (proj1 (Checks 1 ltac:(lia))). }
 assert (D:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { unfold nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (Checks 2 ltac:(lia))). }
 destruct (lift_saved n irr k _ (nextEight i) (twoExtra t) l _ s m v Bs _
   I ltac:(unfold relayIndex in J;unfold nextEight;lia) L Fits (le_n _) A D C V Ge Gap)
   as (dst & Path & Relay).
 exists R,v,dst. split;[exact Paid|]. split;[|exact Relay].
 exact (progress_trans _ _ _ _ Move Path).
Qed.
