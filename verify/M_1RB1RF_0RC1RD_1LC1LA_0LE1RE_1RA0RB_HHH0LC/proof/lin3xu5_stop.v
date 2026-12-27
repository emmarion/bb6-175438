From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie
 e227_to_e335_child e232_to_e493_land e246_to_h10_exit e259_to_i38_budget e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e56_to_e57_ev e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e679_to_e695_base e714_to_x04_gap e715_to_v19_ctwo e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall
 e742_to_v05_band e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj ex4_to_xf1_pass ex4_to_xv5_root f14_to_v07_marg
 f17_to_h93_rows i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite v08_to_xs8_ladmarg v14_to_v15_turn
 v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree w14_to_xf5_mark w22_to_xh1_guard w26_to_xt4_ohead
 w41_rise_to_tail w41_to_xt7_root w60_to_xp0_stop x48_to_xt6_reg x75_to_xu5_line xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xm8_to_xu6_exit
 xs4_to_xs8_stop.
From BusyCoq Require BB62 TM.
From L3 Require lin3e456_mar lin3e9_unit lin3v16_cthree lin3xt6_route.
From L3 Require lin3e221_loop.
Import lin3e659_bound lin3e257_measured lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e705_end lin3e93_sweep lin3xd9_tail lin3e368_origin lin3e41_tow.
Import lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain
 lin3e700_space lin3e712_rest lin3e93_sweep lin3xd9_tail lin3e787_visit lin3e368_origin lin3e787_site lin3e41_tow lin3e570_row lin3e594_prefix
 lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base
 lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail lin3e710_exact lin3e705_gate lin3w41_band lin3w41_tail lin3xt6_reg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
(* The stop CrossOne with a lean head (15/4 < R <= 5, R = X/y) on pinch and fold, for both parities of the turns and every level.
   one_stop_reg : for any RegRoute and any rear, in the form lin3xs4_stop.onePass.
   one_lean_stop : the two routes, front FE, size qeOneP / qeOneF.
   one_whole_stop : with the law for R <= 15/4, the whole range R <= 5 of CrossOne, as a StopOK with one visit of the root (mm = q+1). *)
Definition oneLeanP (k:nat) : Prop := lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne /\ (15*lin3e699_pin.measured k (lastTurn k)<4*2^lin3e83_law.pK k)%Z.
(* One law for both routes. *)
Theorem one_stop_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=lin3xu5_route.oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> oneLeanP k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.FE w (18+4*q+0) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.FE w.
Proof.
 intros RG k q w Kz P64 (St & Ed) Sz. fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_pinch1.one_turns n z Kz) as U1.
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) P64) as Lm. fold q in Lm.
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K)) as (Len & _). cbv zeta in Len.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q.
 destruct (lin3xs4_more.one_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K) St Site) as (c1 & R0 & Ts).
 rewrite <-Len in Rm,Lm|-*.
 assert (Ne:lin3e712_rest.previousGaps k q<>[]) by (intro E;rewrite E in Lm;cbn in Lm;lia).
 destruct (lin3xu5_reg.one_reading_reg n RT M rear c1 RG (PeanoNat.Nat.lt_le_incl _ _ K) St Ed U1 Ne ltac:(clear - Rm;fold k q w;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem one_lean_pinch n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 St. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.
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
Theorem one_lean_fold n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M3 St. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneF n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 0 (PK k+4) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 do 4 eexists. split;[|exact Sz].
 rewrite <-(lin3xu5_reg.oneW_fold n Ev One) in Sz|-*.
 exact (one_stop_reg n z _ _ (reg_fold n Ev One) Kz P64 St Sz).
Qed.
Theorem one_lean_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof. intros n k Kz Z1 P64 [M|M] St;[exact (one_lean_pinch n0 z Kz Z1 P64 M St)|exact (one_lean_fold n0 z Kz Z1 P64 M St)]. Qed.
Theorem one_whole_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M4 St.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Ed|Ed].
 - exact (one_lean_stop n0 z Kz Z1 P64 M4 (conj St Ed)).
 - apply (lin3xs4_stop.stop_one n0 z lin3y03_num.One Kz Z1 P64).
   + exact M4.
   + split;[exact St|right;exact Ed].
Qed.
Theorem one_whole_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 M4 St. destruct (one_whole_pass n0 z Kz Z1 P64 M4 St) as (M & fr & qe & h & Pa & Sz).
 exists M,fr,qe,h. split;[left;exact (conj eq_refl Pa)|exact Sz].
Qed.
