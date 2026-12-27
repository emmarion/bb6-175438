(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie
 e213_to_e220_choice e232_to_e493_land e259_to_i38_budget e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e499_to_e512_hit e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e708_to_x04_series e714_to_x04_gap
 e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e786_to_v10_fold e82_to_e456_cap
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor f11_to_f80_f12_child f14_to_v07_marg f17_to_h93_rows i02_to_v14_face i47_to_v14_pinchs
 v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v21_fser.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space
 lin3e92_crossz lin3e224_class lin3e787_stop lin3e699_guard lin3e699_pin lin3e705_end lin3e706_single lin3f01_tight lin3f01_trail lin3f01_site
 lin3f11_walk lin3f11_trail lin3v09_site lin3v21_tight.
Local Opaque lin3f01_enter.trailIndex measured.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
End lin3v21_fser.

Module lin3v21_four.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e787_visit
 lin3e37_lean lin3e223_place lin3e36_res lin3e35_kap lin3e787_stop lin3f01_enter lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space
 lin3e716_iter lin3e712_rest lin3e93_sweep.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation leanGap := lin3v21_fser.leanGap.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns
 trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition leanRoomFour n : Prop :=
 let k:=level n in let q:=lastTurn k in
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(trailIndex k (18+4*q+3)-2)) (S (S (3+2*(q+2)))) (L6K k)))%Z.
Lemma room_of_lean n :
 6<=level n -> leanRoomFour n -> lin3v09_site.roomGuard n (lastTurn (level n)) CrossFour.
Proof.
 intros K H. unfold leanRoomFour,lin3v09_site.roomGuard in *. cbv zeta in *. right.
 pose proof (proj1 (proj2 (lin3e707_token.large_scale (level n) ltac:(lia)))) as Big.
 unfold lin3v09_head.exactRoom. unfold lin3v21_fser.leanGap in H.
 replace (S (S (S (18+4*lastTurn (level n))))) with (18+4*lastTurn (level n)+3) by lia.
 lia.
Qed.
End lin3v21_four.

Module lin3v21_cthree.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e220_choice
 lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e787_stop lin3f01_enter lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter
 lin3e712_rest lin3e93_sweep.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns
 olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition qeTL n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+3*PK k+9+lin3v08_fold.uT n*(PK k+3)+S (3+2*(q+2)).
End lin3v21_cthree.
