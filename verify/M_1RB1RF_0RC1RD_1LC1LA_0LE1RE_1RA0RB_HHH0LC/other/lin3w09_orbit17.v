From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e35_kap lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e83_law lin3h05_origin lin3h17_e546_gate lin3h18_room lin3h42_rect lin3h92_meter lin3i27_grow lin3i31_cert lin3i31_tower lin3i34_ten lin3i35_inst lin3i37_bridge lin3i37_inst lin3v20_room lin3w08_root lin3w09_root lin3w09_rows17.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e137_cnt lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_e546_gate lin3h18_room.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3w09_rows17.
Unset Lia Cache.
Unset Nia Cache.
Local Notation d2 := (lin3e41_fin.d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation lowD := (lin3i27_grow.lowD d2 ds).
Local Notation lowR := (lin3i27_grow.lowR 13 d2 ds).
Notation lc17 := [(ds 0,bT 0,13*4^11-3);(ds 1,bT 1,13*4^10-3);(ds 2,bT 2,13*4^9-3);(ds 3,bT 3,13*4^8-3);(ds 4,bT 4,13*4^7-3)].
Notation lt17 := [(ds 5,bT 5,13*4^6-3);(ds 6,bT 6,13*4^5-3);(ds 7,bT 7,13*4^4-3);(ds 8,bT 8,13*4^3-3);(ds 9,bT 9,13*4^2-3);(ds 10,bT 10,13*4^1-3);(ds 11,bT 11,13*4^0-3)].
Notation qs17 := [1;1;1;1;1;2;0].
Definition Ht17 (j:nat) : nat := match j with 5 => 13*4^6-3+597 | 6 => 13*4^5-3+149 | 7 => 13*4^4-3+37 | 8 => 13*4^3-3+9 | 9 => 13*4^2-3+2 | _ => 13*4^1-3+0 end.
Definition qt17 (j:nat) : nat := match j with 10 => 2 | _ => 1 end.
Definition ties17 : Prop := forall j, 5<=j<=10 -> exists W U K, lin3h42_rect.rowRect (ds j) W (childClock (lowD j) (lowR j)) U K /\
 8+4*Ht17 j+qt17 j<=U /\ 5+2*Ht17 j<=K.
Lemma m17_same : m17=lin3w08_root.m17.
Proof. unfold lin3w08_root.m17. lia. Qed.
Lemma lim17 : forall Q, Q<=4*m17+11 -> RLt (level 13) Q.
Proof. intros Q H. apply lin3w08_root.limit17. rewrite <-m17_same. revert H. generalize m17. clear. intros. lia. Qed.
Lemma early17 : 4*m17+14<=lin3h92_meter.lastTurnL 17.
Proof. pose proof lin3w08_root.late17 as L. rewrite <-m17_same in L. revert L. generalize m17 (lin3h92_meter.lastTurnL 17). clear. intros. lia. Qed.
Lemma room17 : forall Q, Q<=4*m17+11 -> lin3h05_origin.roomAtO true 13 Q.
Proof.
 intros Q H. pose proof (lin3v20_room.line_room 13 eq_refl ltac:(clear;unfold level;lia)) as (R1 & _). change (level 13) with 17 in R1.
 pose proof early17 as E. pose proof lin3w08_root.m17_val as V. rewrite <-m17_same in V.
 apply lin3h18_room.exact_roomO;[clear;unfold level;lia| |].
 - change (lin3e83_law.pK (level 13)) with (Z.of_nat (lin3e35_kap.P0K 17)). rewrite lin3i31_cert.p0_seventeen.
   change (Z.of_nat (level 13)) with 17%Z. clear R1 E. revert H V. generalize m17. clear. intros. lia.
 - revert R1 E H. generalize m17 (lin3h92_meter.lastTurnL 17) (lin3e137_cnt.kL 14). clear. intros. lia.
Qed.
Lemma tie17 j h k q l' qs' P g : ties17 -> 5<=j<=10 -> Ht17 j=h+k -> qt17 j=q -> P=dP (ds j) -> (forall i,g i=rowIn (ds j) (bT j) i) ->
 lin3i37_bridge.tcnt l' qs'=k -> lin3i37_bridge.tieOK l' qs' (Pnx (dP (ds j))) (childClock (ds j) (bT j)) h ->
 lin3i37_bridge.tieOK ((ds j,bT j,h)::l') (q::qs') P g (thirdDate h).
Proof.
 intros TI J EH Eq EP Eg Ek OK. destruct (TI j J) as (W & U & K & R & HU & HK). rewrite EH in HU,HK. rewrite Eq in HU.
 assert (Q3:q<=3) by (rewrite <-Eq;clear;do 11 (destruct j as [|j];[cbn;repeat constructor|]);cbn;repeat constructor).
 exact (lin3i37_inst.tie_step (ds j) (bT j) h k q l' qs' P g _ W _ U K R (eq_sym (lin3i27_grow.baseT_low 13 d2 ds j)) EP eq_refl Eg Ek Q3 HU HK OK).
Qed.
Theorem seventeen_tie : ties17 -> lin3i37_bridge.tieOK lt17 qs17 (Pnx (dP (ds 4))) (childClock (ds 4) (bT 4)) (13*4^7-3).
Proof.
 intro TI.
 rewrite <-(lin3i37_inst.third_ten 6).
 apply (tie17 5 _ 597 1);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 4 ltac:(clear;lia))|exact (fun i=>link17 4 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 5).
 apply (tie17 6 _ 149 1);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 5 ltac:(clear;lia))|exact (fun i=>link17 5 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 4).
 apply (tie17 7 _ 37 1);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 6 ltac:(clear;lia))|exact (fun i=>link17 6 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 3).
 apply (tie17 8 _ 9 1);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 7 ltac:(clear;lia))|exact (fun i=>link17 7 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 2).
 apply (tie17 9 _ 2 1);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 8 ltac:(clear;lia))|exact (fun i=>link17 8 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 1).
 apply (tie17 10 _ 0 2);[exact TI|clear;lia|reflexivity|reflexivity|exact (size17 9 ltac:(clear;lia))|exact (fun i=>link17 9 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 0).
 destruct lin3i35_inst.seventeen_tower_ten as (Wf & _ & T & _).
 destruct (T 11 (le_n _)) as (RA & Pay & _).
 change (3*4^(11-11)-3+4^(11-11)*10) with 10 in Pay.
 cbn [lin3i37_bridge.tieOK lin3i37_bridge.tcnt tl hd].
 split;[exact (size17 10 ltac:(clear;lia))|]. split;[reflexivity|].
 split;[intro i;exact (link17 10 i ltac:(clear;lia))|]. split;[exact RA|].
 split;[intros i Hi;apply Pay;change (13*4^0-3+0) with 10 in Hi;exact Hi|].
 split;[clear;lia|]. split;[intros v Hv;exfalso;clear - Hv;lia|exact I].
Qed.
Lemma count17 : lin3i37_bridge.tcnt lt17 qs17=2389.
Proof. reflexivity. Qed.
Lemma index17 : 13*4^7-3+lin3i37_bridge.tcnt lt17 qs17=h17.
Proof.
 rewrite count17. replace (4^7) with (4*4096) by (rewrite (Nat.pow_succ_r' 4 6);reflexivity). clear. lia.
Qed.
Theorem seventeen_orbit : rows17 -> ties17 ->
 lin3w09_root.midOrbitR 13 m17 25 lc17 lt17 qs17 (13*4^7-3) (Pnx (dP (ds 4))) (childClock (ds 4) (bT 4)) ws17.
Proof.
 intros N TI. unfold lin3w09_root.midOrbitR. change (level 13-6) with 11. rewrite index17.
 split;[rewrite lin3i37_inst.moved_ten;reflexivity|].
 split.
 { split;[exact (eq_sym (lin3i37_inst.third_ten 11))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 10))|].
   split;[exact (eq_sym (lin3i37_inst.third_ten 9))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 8))|].
   split;[exact (eq_sym (lin3i37_inst.third_ten 7))|]. split;[reflexivity|exact I]. }
 split;[reflexivity|].
 split;[rewrite (lin3i34_ten.dsc_size (level 13) 4);reflexivity|].
 split;[reflexivity|].
 split;[rewrite count17;clear;lia|].
 split;[exact (seventeen_visits lim17 N room17)|].
 split;[exact (seventeen_tie TI)|].
 split;[exact lim17|]. split;[exact room17|].
 exact (seventeen_cutsL lim17 N).
Qed.
