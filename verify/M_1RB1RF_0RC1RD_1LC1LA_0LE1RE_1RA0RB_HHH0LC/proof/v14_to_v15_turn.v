(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e197_to_e213_contact
 e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e259_to_i38_budget e343_to_e695_law e395_to_e761_measure e445_to_i49_final e448_to_f23_slots
 e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap
 e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e786_to_v10_fold e82_to_e456_cap
 f14_to_v07_marg f17_to_h93_rows i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v14_cross.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e221_loop lin3r_rules lin3e227_relay lin3e699_guard lin3e671_law
 lin3e786_switch lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e91_chain
 lin3e700_space lin3e716_iter.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition qeCrossP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+2*PK k+6+turnsLeft m (S (18+4*q))*(PK k+3)+(3+2*(q+2)).
Definition qeCrossF n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 2*PK k+7+turnsLeft m (S (18+4*q))*(PK k+3)+twoExtra (S (S (3+2*q))).
End lin3v14_cross.

Module lin3v14_twin.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e787_visit
 lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e91_chain lin3e787_site lin3e716_iter lin3e712_rest.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns
 lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition frMP n : lin3f27_link.front :=
 if Nat.even (lin3v08_fold.uT n) then lin3f27_link.F1 else lin3f27_link.FE.
Definition qeMP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let S0:=lin3e456_mar.sweep_size m+3*PK k+9+lin3v08_fold.uT n*(PK k+3) in
 if Nat.even (lin3v08_fold.uT n) then S0+S d else S0+d.
Local Transparent upperP.
End lin3v14_twin.

Module lin3v15_turn.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law lin3e223_place lin3e705_end lin3e504_hist
 lin3e137_cnt.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma turns_four_any6 n z : level n=z+6 -> 4<=lin3v08_fold.uT n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn6 n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (4+z) ltac:(lia)) as P0.
 unfold lin3v08_fold.uT,turnsLeft,leftCount.
 revert R4 P0. generalize (4^(4+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
Lemma turns_four_any n z : level n=z+7 -> 4<=lin3v08_fold.uT n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold lin3v08_fold.uT,turnsLeft,leftCount.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
End lin3v15_turn.
