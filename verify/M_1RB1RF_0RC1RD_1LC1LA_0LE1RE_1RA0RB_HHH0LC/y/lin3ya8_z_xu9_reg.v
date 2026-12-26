(* lin3ya8_z_xu9_reg: lin3xu9_reg over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e709_walk lin3h94_tail lin3i16_three.
From L3 Require lin3xu9_two lin3ya8_z_xu9_two.
From L3 Require lin3e20_zone lin3e456_mar lin3e700_space lin3e705_end lin3f01_enter lin3f01_site lin3i05_law lin3i08_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e20_zone lin3e227_relay lin3e257_measured lin3e395_band lin3e456_mar lin3e504_hist lin3e659_bound lin3e700_space lin3e705_end lin3e707_token lin3e714_train lin3f01_site lin3f27_link lin3i08_pass lin3v08_exit lin3v08_fold lin3v14_twin lin3v15_turn.
From L3 Require lin3f01_enter lin3ex4_pass lin3v15_turn.
From L3 Require lin3i08_pass lin3e395_band lin3e456_mar.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require Import lin3xt6_reg lin3ya8_z_xt6_reg.
From L3 Require lin3ya8_z_xu9_route lin3xs4_stop lin3ya3_z_xs4_stop lin3xi9_pass lin3xs6_z_xi9_pass lin3e699_pin lin3v08_exit lin3ex4_pass lin3e37_lean lin3e96_ind lin3f01_trail lin3f01_enter lin3e20_zone lin3h05_origin lin3e227_relay lin3e700_space lin3f01_site.
From L3 Require Import lin3xu9_reg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
Theorem drop_exit_route n (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> dropTwo k q -> 4<=u -> lin3xs4_stop.siteR n rear src ->
 exists v R mid,src -[tm]->+ mid /\ (lin3e37_lean.L6K k<=v)%N /\ lin3f01_trail.tailAt n (lin3e96_ind.Lres m (Fb1R m)) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R mid /\
  rt_land RT (Fb1R m) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R (lin3ya8_z_xu9_route.dropsP RT u (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h u K7 B U4 Site.
 pose proof (lin3xu9_two.choice_stop k q K7 eq_refl (drop_choice k K7 B)) as Test.
 destruct (lin3xu9_two.any_site n rear src K7 (drop_choice k K7 B) Site) as (v & vs & g & p & rest & Rt & mid & Run & Pay & Bv & Rear & At).
 fold k q in Pay,Bv,Rear,At.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3ya8_z_xu9_two.any_drops false n RT (Fb1R m) q v vs g p rest Rt (lin3e20_zone.trailRuns (previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];lia).
 rewrite Ej,Ed in T.
 assert (Eh:h=S (S (18+4*q))) by (unfold h;clear;lia).
 assert (U4':4<=lin3h94_tail.turnsLeftO false (S n) (S (S (18+4*q)))) by (rewrite <-Eh;exact U4).
 specialize (T L Room2 Test U4' Pay Bv Rear).
 exists v,(lin3e20_zone.trailRuns (vs++[g]) Rt),mid. unfold u. rewrite Eh. split;[exact Run|]. split;[exact Pay|]. split;[exact At|]. exact T.
Qed.
Definition dropsQ n (RT:Route false n) := let k:=level n in lin3ya8_z_xu9_route.dropsW RT (uT n) (S (3+2*(lastTurn k+2))).
Theorem drop_reading_reg n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 7<=k -> dropTwo k q -> 4<=uT n -> dropsQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k) ->
 lin3ya3_z_xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros [Er Ex Ld] k q K7 B U4 Lim. unfold lin3ya3_z_xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (drop_exit_route n RT rear c K7 B U4 Site) as (v & R & mid & Run & Pay & At & T). fold k q in Run,Pay,At,T.
 destruct (Ld _ _ _ _ _ _ _ _ T mid At) as (dst & Run2 & At2).
 unfold lin3ya8_z_xu9_route.dropsP in At2. rewrite Er,Ex in At2.
 change (lin3ya8_z_xu9_route.dropsW RT (turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))) with (dropsQ n RT) in At2.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(fold k;lia))) as Big.
 assert (Q64:64<=dropsQ n RT) by (unfold dropsQ,lin3ya8_z_xu9_route.dropsW,PK in *;clear - Sz Tg0 Big U4;lia).
 destruct (lin3xs6_z_xi9_pass.read_saved n _ _ rear dst K7 Q64 Lim At2) as (e & R3 & At3).
 exists e. split;[|exact At3]. exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R3).
Qed.
Theorem drop_stop_reg n z RT M h : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> dropTwo k q -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT) h -> lin3ya3_z_xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros RG k q Kz B Sz. exact (drop_reading_reg n RT M RG ltac:(fold k;clear - Kz;lia) B (lin3v15_turn.turns_four_any n z Kz) (lin3xs6_z_xi9_pass.size_room n z _ _ _ _ Kz Sz)).
Qed.
Lemma pinch_dropsQ n Ev Two : dropsQ n (route_odd n Ev Two)=lin3v14_twin.qeMP n.
Proof.
 rewrite lin3xi9_pass.pinch_qe. unfold dropsQ,lin3ya8_z_xu9_route.dropsW,route_odd. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Two. unfold lin3e709_walk.lastSide.
 destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Lemma fold_dropsQ n Ev One : dropsQ n (route_even false n Ev One)=lin3xi9_pass.qeSF n.
Proof.
 unfold dropsQ,lin3ya8_z_xu9_route.dropsW,route_even,lin3xi9_pass.qeSF,lin3v08_exit.shortSize. cbv zeta. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 rewrite Ev,One. unfold lin3e709_walk.lastSide. destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Theorem drop_stop_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 -> dropTwo k q -> lin3ya3_z_xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 pose proof (route_pinch n K4) as RT0. clear RT0.
 set (Ev:=proj1 (lin3i05_law.two_left n K4)). set (Two:=proj2 (lin3i05_law.two_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(pinch_dropsQ n Ev Two) in Sz|-*. exact (drop_stop_reg n z _ _ _ (reg_pinch n Ev Two) Kz B Sz).
Qed.
Theorem drop_stop_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> dropTwo k q -> lin3ya3_z_xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 set (Ev:=proj1 (lin3i16_three.three_left n K4)). set (One:=proj2 (lin3i16_three.three_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(fold_dropsQ n Ev One) in Sz|-*. exact (drop_stop_reg n z _ _ _ (reg_fold n Ev One) Kz B Sz).
Qed.
