From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e710_exact lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3e9_unit lin3ex4_pass lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_join lin3i08_pass lin3i08_root lin3i09_gate lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w01_gen lin3w23_marker lin3w24_room lin3w26_lean lin3w41_band lin3w41_tail lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3w59_read lin3w59_word lin3w60_step lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3x92_cap lin3xd9_pass lin3xe0_pass lin3xe0_read lin3xe0_site lin3xe9_pass lin3xf1_pass lin3xf5_pass lin3xg0_pass lin3xi9_pass lin3xm8_room lin3xm8_site lin3xm8_stop lin3xn0_fold lin3xp0_read lin3xp0_site lin3xp0_stop lin3xp1_site lin3xp1_stop lin3xq9_fold lin3xs4_stop lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Open Scope nat_scope.
From L3 Require Import lin3xd9_band lin3xd9_tail lin3xd9_site lin3xd9_read lin3e787_visit lin3e368_origin lin3e787_site lin3e705_gate.
Local Open Scope nat_scope.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation twoPass := lin3xs4_stop.twoPass.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation selected := lin3e787_site.selected.
Local Notation uT := lin3v08_fold.uT.
Local Notation stopP := lin3y03_num.stopP.
Local Notation ThreeLean := lin3y03_num.ThreeLean.
From L3 Require Import lin3e41_tow lin3e570_row lin3e594_prefix lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail lin3e710_exact lin3e705_gate lin3w41_band lin3w41_tail.
Local Open Scope nat_scope.
From L3 Require lin3xt6_route lin3xt6_reg lin3xt4_ostop lin3xs4_stop lin3xs4_more lin3ex4_pass lin3v16_modes lin3y03_num lin3xu5_route lin3xu5_reg lin3xp1_stop.
From L3 Require Import lin3xt6_reg.
Local Open Scope nat_scope.
(* lin3xu5_stop: THE STOP PART "CrossOne with a LEAN head" (15/4 < R <= 5, R = X/y) ON PINCH AND FOLD, both turn parities; level a variable.
   one_stop_reg: once for any RegRoute, as lin3xs4_stop.onePass (any rear).  one_lean_stop: the two routes, front FE, size qeOneP / qeOneF.
   one_whole_stop: with the old stop One (R <= 15/4) the whole mode CrossOne (R <= 5), no premise on the head, no premise on the parity; as PRODUCT's StopOK with one visit of the root (mm = q+1). *)
Definition oneLeanP (k:nat) : Prop := lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne /\ (15*lin3e699_pin.measured k (lastTurn k)<4*2^lin3e83_law.pK k)%Z.
Theorem one_stop_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=lin3xu5_route.oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> oneLeanP k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.FE w (18+4*q+0) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.FE w.
Proof.
 intros RG k q w Kz P64 (St & Ed) Sz. fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w48_c_w23_pinch1.one_turns n z Kz) as U1.
 pose proof (lin3w23_marker.last_marker k K P64) as Lm. fold q in Lm.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q.
 destruct (lin3xs4_more.one_siteO n rear c K St Site) as (c1 & R0 & Ts).
 rewrite <-Len in Rm,Lm|-*.
 assert (Ne:lin3e712_rest.previousGaps k q<>[]) by (intro E;rewrite E in Lm;cbn in Lm;lia).
 destruct (lin3xu5_reg.one_reading_reg n RT M rear c1 RG K St Ed U1 Ne ltac:(clear - Rm;fold k q w;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem one_lean_pinch n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 St. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 do 4 eexists. split;[|exact Sz].
 rewrite <-(lin3xu5_reg.oneW_pinch n Ev Two) in Sz|-*.
 exact (one_stop_reg n z _ _ (reg_pinch n Ev Two) Kz P64 St Sz).
Qed.
Theorem one_lean_fold n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M3 St. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneF n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 0 (PK k+4) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 do 4 eexists. split;[|exact Sz].
 rewrite <-(lin3xu5_reg.oneW_fold n Ev One) in Sz|-*.
 exact (one_stop_reg n z _ _ (reg_fold n Ev One) Kz P64 St Sz).
Qed.
Theorem one_lean_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof. intros n k Kz Z1 P64 [M|M] St;[exact (one_lean_pinch n0 z Kz Z1 P64 M St)|exact (one_lean_fold n0 z Kz Z1 P64 M St)]. Qed.
Theorem one_whole_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M4 St.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Ed|Ed].
 - exact (one_lean_stop n0 z Kz Z1 P64 M4 (conj St Ed)).
 - apply (lin3xs4_stop.stop_one n0 z lin3y03_num.One Kz Z1 P64).
   + change (level (S n0)) with k. destruct M4 as [E|E];unfold lin3ex4_pass.stopR;rewrite E;reflexivity.
   + split;[exact St|right;exact Ed].
Qed.
Theorem one_whole_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 M4 St. destruct (one_whole_pass n0 z Kz Z1 P64 M4 St) as (M & fr & qe & h & Pa & Sz).
 exists M,fr,qe,h. split;[left;exact (conj eq_refl Pa)|exact Sz].
Qed.
(* CONTROL: the two pinch theorems that existed, re-derived with their own types: lin3xt4_ostop.one_odd_stop (538's stop, odd turns, lean) and lin3xp1_stop.one_any_stop (286's stop, even turns, any head) *)
Definition same_pinch_odd : ltac:(let T := type of @lin3xt4_ostop.one_odd_stop in exact T).
Proof.
 intros n0 z n k Kz Z1 P64 M2 _ St. destruct (one_lean_pinch n0 z Kz Z1 P64 M2 St) as (M & fr & qe & h & Pa & Sz).
 exists M,fr,qe,h. split;[exact (proj1 (lin3xs4_stop.one_both _ _ _ _ Pa))|exact Sz].
Qed.
Definition same_pinch_even : ltac:(let T := type of @lin3xp1_stop.one_any_stop in exact T).
Proof.
 intros n0 z n k Kz Z1 P64 M2 _ St. destruct (one_whole_pass n0 z Kz Z1 P64 (or_introl M2) St) as (M & fr & qe & h & Pa & Sz).
 exists M,fr,qe,h. split;[exact (proj1 (lin3xs4_stop.one_both _ _ _ _ Pa))|exact Sz].
Qed.
