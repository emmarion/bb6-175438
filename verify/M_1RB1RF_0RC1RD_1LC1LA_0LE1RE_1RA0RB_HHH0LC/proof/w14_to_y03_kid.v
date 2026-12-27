(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import e110_to_h08_path e111_to_e612_bound e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e30_to_e40_chk
 e313_to_e593_input e318_to_e675_turn e343_to_e695_law e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e565_to_exv_law e586_to_e762_edge e648_to_x93_return e650_to_xv4_visit e674_to_i47_put
 e687_to_x04_spent e725_space_to_space e736_to_x05_slot e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj
 ex1_to_ya1_cond ex4_to_xf1_pass f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop i04_to_v06_grow i04_to_w08_occ i12_to_w12_guards i24_to_x05_three
 v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head w24_to_xs9_two w27_to_xt0_tall w41_to_xt3_two w41_to_xt7_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w14_dec.
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e227_upper lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e699_guard lin3e38_lvl
 lin3e437_six lin3e668_law lin3e728_guard lin3e584_row lin3e695_law lin3e787_stop lin3f01_guard lin3f56_shape lin3e570_row lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e318_three lin3e729_ready lin3e663_rate lin3f58_third lin3f59_rows lin3e765_back lin3f34_rows lin3e653_site
 lin3e653_find lin3e653_start lin3e565_tail lin3e584_plan lin3e725_tag lin3f34_entry lin3f68_rooms lin3f27_link lin3w14_head.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation backF1 := lin3w12_guards.backF1.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate
 P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg.
Lemma slots_shape d r u : 9<=u -> let '(_,_,a,b):=returnFields d r u in
 (match a with Some _=>true | None=>false end,match b with Some _=>true | None=>false end)=
 match (u-9) mod 4 with 0=>(false,false) | 1=>(true,false) | 2=>(false,true) | _=>(true,true) end.
Proof.
 intro U. pose proof (lin3v22_rows.kind_shape d r u U) as S. pose proof (lin3v22_rows.mod_shift u U) as M.
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B. rewrite M. unfold lin3f68_rooms.fshape in S.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct (u mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S |- *;try discriminate S;reflexivity.
Qed.
Lemma half_pos u : 9<=u -> exists a,u/2=S a.
Proof. intro U. exists (u/2-1). pose proof (Nat.div_mod_eq u 2) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia. Qed.
Lemma front_cut4 d r u m fr : 9<=u -> u<m ->
 lin3v23_rowt.rowFront4 d r u m (returnFields d r u) fr=frontOf ((u-9) mod 4).
Proof.
 intros U J. pose proof (slots_shape d r u U) as S. unfold lin3v23_rowt.rowFront4.
 replace (m-u) with (Datatypes.S (m-u-1)) by lia. cbn [lin3f27_link.midFront].
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as B.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct ((u-9) mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S;try discriminate S;reflexivity.
Qed.
Lemma front_tie4 d r u fr : 9<=u ->
 lin3v23_rowt.rowFront4 d r u u (returnFields d r u) fr=
 (if lin3w12_level.isF1 fr then backF1 ((u-9) mod 4) else frontOf ((u-9) mod 4)).
Proof.
 intro U. pose proof (slots_shape d r u U) as S. unfold lin3v23_rowt.rowFront4. rewrite Nat.sub_diag. cbn [lin3f27_link.midFront savedCount].
 destruct (half_pos u U) as (h & ->).
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as B.
 destruct (returnFields d r u) as [[[x y] a] b].
 destruct ((u-9) mod 4) as [|[|[|[|c]]]];[..|lia];destruct a,b;cbn in S;try discriminate S;destruct fr;reflexivity.
Qed.
Lemma tie_dec4 d r u v fr : 9<=u -> lin3v23_rows.rowDec4 (d,r,u,u,v) fr.
Proof.
 intro U. split;[exact U|]. left. split;[reflexivity|]. destruct (half_pos u U) as (h & ->).
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B. unfold frontFits.
 destruct (u mod 4) as [|[|[|[|c]]]];[..|lia];destruct fr;cbn;first [left;exact I|left;discriminate|left;reflexivity|right;left;split;reflexivity|right;right;split;[reflexivity|discriminate]].
Qed.
End lin3w14_dec.

Module lin3w41_level.
Import lin3e257_measured lin3e555_order lin3e221_loop lin3r_rules lin3e27_geo lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e699_bound
 lin3e699_guard lin3e504_hist lin3e696_last lin3e437_six lin3e554_source lin3e668_law lin3e756_wide lin3e695_law lin3e137_cnt lin3e705_end
 lin3e659_bound lin3e729_caller lin3e653_start lin3f68_mark lin3f27_link.
Local Opaque lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow
 wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma lift_sides n z : let k:=level n in let q:=lastTurn k in k=z+7 ->
 2*(18+4*q)+12<=cntA (S n) false /\ 4<=turnsLeft (S n) (lin3e705_gate.tailPairs q).
Proof.
 intros k q Ek.
 pose proof (lin3w01_gen.trail_count n z Ek) as Rm. fold k q in Rm.
 split;[exact Rm|].
 destruct (lin3v06_coarse.coarse_turn n z Ek) as (R4 & _). cbv zeta in R4. fold k q in R4.
 assert (Q:16<=4^(5+z)) by (change 16 with (4^2);apply Nat.pow_le_mono_r;lia).
 destruct (lin3e705_end.turns_spec (S n) (lin3e705_gate.tailPairs q) ltac:(clear -Rm;unfold lin3e705_gate.tailPairs;lia)) as (E1 & E2).
 unfold lin3e705_gate.tailPairs in *.
 assert (Lc:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;match goal with |- context [if ?b then _ else _] => destruct b end;lia).
 clear -R4 E2 Lc Q. lia.
Qed.
End lin3w41_level.

Module lin3y03_kid.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast.
Definition hhOf (s:stopKind) (q:nat) : nat := match s with Two => 19+4*q | Three | Full => 20+4*q | Four => 21+4*q | One => 18+4*q end.
Definition cbOf (s:stopKind) (b:nat) : nat := match s with Two => 2*b+4 | Three | Full => 3*b+8 | Four => 4*b+9 | One => b+4 end.
End lin3y03_kid.
