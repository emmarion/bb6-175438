(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e232_to_e493_land e259_to_i38_budget e307_to_xi2_seed e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e409_to_h50_bridge e437_to_e566_core
 e445_to_i49_final e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e565_to_exv_law e585_to_e684_depth e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot
 e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e774_to_xy4_slot2 e786_to_v10_fold e83_to_e89_tokj
 ex4_to_xv5_root exv_to_exv_rows f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i12_to_w12_guards
 i24_to_x05_three i47_to_v14_pinchs v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w24_to_xs9_two w27_to_xt0_tall w41_to_xt7_root
 xi2_to_xt2_prod.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xe2_num.
(* The front after an unpaid row at an odd date (oddFront), computed from the date as an integer. *)
Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link
 lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row lin3w11_rows lin3w11_tests lin3w12_level lin3w48_fast lin3xe2_rows.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Definition oddFront (U:Z) : lin3f27_link.front := if (U mod 4=?1)%Z then FV else F1.
Lemma odd_front u U : Z.of_nat u=U -> lin3xe2_row.lowFront u=oddFront U.
Proof.
 intros <-. unfold lin3xe2_row.lowFront,oddFront. change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod.
 destruct (Nat.eqb_spec (u mod 4) 1) as [E|E];[rewrite E;reflexivity|]. rewrite (proj2 (Z.eqb_neq _ _)) by lia. reflexivity.
Qed.
Local Opaque cutT.
End lin3xe2_num.

Module lin3xs4_rows.
(* Row two as a part of a level step. *)
Import List lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules
 lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Transparent lin3e786_switch.secondOut.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondRow := lin3i48_shape.secondRow.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation secondToll := lin3e786_switch.secondToll.
Section Rows.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Lemma k7 : 6<=k. Proof. clear - Kz. lia. Qed.
(* Second row: what the visit leaves *)

Theorem second_law_three : lin3e786_test.secondOK k=true -> secondToll k=true -> SecondLaw n0 (S C) (secondOcc k).
Proof.
 intros S2 Tl. split;[exact S2|]. intro U.
 exact (lin3i08_ten.second_row k (S C) U Tl ltac:(pose proof (lin3v18_second.horizon_final k k7);pose proof (lin3x05_pass.final_le C);lia)).
Qed.

Theorem second_law_tight : lin3e786_test.secondOK k=true -> secondToll k=true -> SecondLaw n0 C (secondRow k).
Proof. intros S2 Tl. split;[exact S2|]. intro U. exact (lin3i08_ten.second_row k C U Tl (lin3v18_second.horizon_final k k7)). Qed.
(* one more visit costs at most T/16 *)
Lemma scale_big : 16*Pnx (Pnx P)<=T /\ 64*C<=T.
Proof.
 pose proof (lin3v06_grow.coarse_all n z Kz) as (R1 & _). cbv zeta in R1.
 pose proof (lin3v05_band.top_facts k z Kz) as (HF & _ & HT & _ & _ & F1k & _). cbv zeta in HF,HT,F1k.
 assert (TP:16*Pnx (Pnx P)<=T).
 { rewrite <-(lin3i48_shape.scale_top k z). destruct z as [|z0];[cbn [Nat.add lin3f27_fold.liftP];unfold Pnx;lia|]. cbn [Nat.add lin3f27_fold.liftP].
   pose proof (lin3i49_form.lift_le z0 (Pnx (Pnx (Pnx (Pnx (Pnx P)))))) as L. unfold Pnx in *. lia. }
 split;[exact TP|].
 assert (FT:1024*4^(5+z)<=T).
 { refine (Nat.le_trans _ _ _ _ HT). rewrite Nat.mul_comm. apply Nat.mul_le_mono_l. lia. }
 revert FT R1. generalize T,(4^(5+z)). intros T0 F0 FT R1. lia.
Qed.
Lemma final_more : 12<=C -> C mod 4=3 -> lin3e668_law.finalCall (S C)=S (finalK k).
Proof. exact (lin3x05_slot.final_next C). Qed.

End Rows.
End lin3xs4_rows.
