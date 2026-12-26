(* lin3xs6_z_w48_c_w37_level: lin3w48_c_w37_level WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w48_c_w37_level. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e318_ratio lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3i22_rear lin3i45_band lin3r_rules lin3v05_end lin3v06_coarse lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3w01_gen lin3w07_pair lin3xs6_z_w07_pair lin3w11_rows lin3w13_rootg lin3w37_chain lin3xs6_z_w37_chain lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w14_dec lin3xs6_z_w48_c_w14_dec lin3w48_c_w14_facts lin3xs6_z_w48_c_w14_facts lin3x04_step lin3xs6_z_x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e699_guard.
From L3 Require Import lin3e705_end lin3e659_bound lin3e504_hist lin3e695_law lin3f18_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3e728_guard lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_entry lin3e786_switch lin3e786_test lin3e695_law lin3e137_cnt lin3e705_end lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f34_entry lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_step lin3xs6_z_x04_step lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w48_c_w37_level.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Open Scope nat_scope.
Local Notation vK k := (returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation rowsPrem n z fo yhi ws := (lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn (level n)) (PK (level n)+4)
  (21+botMg (vK (level n)))%Z (botFront FE (vK (level n))) fo yhi ws).
Theorem child_step_wide2 n0 z X F U2 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 lin3e785_join.entryPrices k z Inner -> rowsPrem n z fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Pk W Sg First C12 M2 EX EF T G EP Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (wide_sides n z Ek Pk W) as (Rm & U4 & Ln).
 destruct (second_only n X F U2 K7 EX EF T G) as (_ & St & S2 & SE).
 assert (C1:32<=PK k+4) by (pose proof (pk_big k K7);lia).
 exact (lin3xs6_z_w37_chain.child_step_wideG n0 z (2*P+6) fo ws yhi src Ek K4 Z1 EP S2 (or_introl First) W Rm U4 Ln Sg
   (child_root_twoH n (PK k+4) K7 First C12 M2) St SE Rows Start Nx).
Qed.
Theorem child_step_wide3 n0 z X F U2 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 lin3e785_join.entryPrices k z Inner -> rowsPrem n z fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Pk W Sg First C12 M3 Cq EX EF T G EP Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (wide_sides n z Ek Pk W) as (Rm & U4 & Ln).
 destruct (second_only n X F U2 K7 EX EF T G) as (_ & St & S2 & SE).
 assert (C1:32<=PK k+4) by (pose proof (pk_big k K7);lia).
 exact (lin3xs6_z_w37_chain.child_step_wideG n0 z (3*P+7) fo ws yhi src Ek K4 Z1 EP S2 (or_introl First) W Rm U4 Ln Sg
   (child_root_threeH n (PK k+4) K7 C1 First C12 M3 Cq) St SE Rows Start Nx).
Qed.
Lemma rows_numbers n z X F U2 U3 U4 us : let k:=level n in let q:=lastTurn k in
 k=z+7 -> 7<=k -> (Z.of_nat z<=Z.of_nat z)%Z -> pK k=X -> Z.of_nat (finalK k)=F ->
 lin3xs6_z_w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true -> lin3w48_c_w12_level.fronts U4 us z=F1 ->
 rowsPrem n z (lin3v23_rowt.rowsFront4 (botFront FE (vK k)) (lin3f34_entry.rearRows k z)) (lin3v22_cap.yhiOf n z) (lin3f34_entry.rearRows k z).
Proof.
 intros k q Ek K7 Zc EX EF T Ct Last. apply lin3xs6_z_w37_chain.rows_paidW. pose proof (botMg_bound (vK k)) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) Ek ltac:(fold k q;lia)) as LF.
 exact (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) (21+botMg (vK k))%Z (botFront FE (vK k)) Ek ltac:(lia) LF Zc
   (lin3xs6_z_w48_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last)).
Qed.
Theorem child_level_step_wide2 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3xs6_z_w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z -> lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Pk W Sg First C12 M2 EX EF T Ct G Last Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_w48_c_w12_level.parts k z X F U2 U3 U4 us K7 Ek T) as (Cut & _).
 exact (child_step_wide2 n0 z X F U2 _ _ _ src Ek K4 Z1 Pk W Sg First C12 M2 EX EF Cut G (lin3xs6_z_w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T)
   (rows_numbers n z X F U2 U3 U4 us Ek K7 Zc EX EF T Ct Last) Start Nx).
Qed.
Theorem child_level_step_wide3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3xs6_z_w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z -> lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Pk W Sg First C12 M3 Cq EX EF T Ct G Last Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_w48_c_w12_level.parts k z X F U2 U3 U4 us K7 Ek T) as (Cut & _).
 exact (child_step_wide3 n0 z X F U2 _ _ _ src Ek K4 Z1 Pk W Sg First C12 M3 Cq EX EF Cut G (lin3xs6_z_w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T)
   (rows_numbers n z X F U2 U3 U4 us Ek K7 Zc EX EF T Ct Last) Start Nx).
Qed.
