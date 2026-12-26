From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e318_ratio lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex7_c_w12_level lin3ex7_c_w14_dec lin3ex7_c_w14_facts lin3ex7_pow lin3f18_sweep lin3f27_fold lin3f27_link lin3f34_entry lin3i22_rear lin3i45_band lin3r_rules lin3v05_end lin3v06_coarse lin3v19_floor lin3v19_hbot lin3v22_cap lin3v23_chain lin3v23_low lin3v23_rows lin3v23_rowt lin3w01_gen lin3w07_pair lin3w11_rows lin3w13_rootg lin3w37_chain lin3x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e659_bound lin3e504_hist lin3e695_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e728_guard lin3e729_caller lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_entry lin3e786_switch lin3e786_test lin3e695_law lin3e137_cnt lin3e705_end lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3f34_entry lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f34_entry lin3f27_link lin3v19_hbot.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
From L3 Require Import lin3x04_step lin3v19_hbot.
Local Open Scope nat_scope.
Theorem second_only n X F U2 :
 let k:=level n in 7<=k -> pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 Z.of_nat (horizonX k)=U2 /\ secondToll k=true /\ lin3e786_test.secondOK k=true /\ lin3w07_pair.secondEnds0 n.
Proof.
 intros k K EX EF P G.
 assert (Lo:(9<=U2)%Z).
 { pose proof P as Q. unfold lin3ex7_c_w12_level.cutT in Q. repeat rewrite Bool.andb_true_iff in Q. destruct Q as (((((_ & _) & _) & _) & H) & _). apply Z.leb_le. exact H. }
 destruct (lin3ex7_c_w12_level.cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(lia) ltac:(lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (lin3w11_rows.second_cut k h K S0 H1) as (Eu & _ & Tl & Ok).
 assert (V2:Z.of_nat (horizonX k)=U2) by (rewrite Eu;lia).
 split;[exact V2|]. split;[exact Tl|]. split;[exact Ok|].
 pose proof (lin3w11_rows.row_second k K) as R.
 assert (Hv:(lin3e227_upper.tollL (dP (secondD k))<=valueAt (secondD k) (initialUpper k) (horizonX k) (horizonX k/2-2))%Z).
 { rewrite Eu. exact (lin3w11_rows.row_high k 0 _ _ (S h) (S h/2-2) K R ltac:(pose proof (Nat.Div0.mul_div_le (S h) 2);lia) H2). }
 assert (Lv:(valueAt (secondD k) (initialUpper k) (finalK k) 0<=AP (dP (secondD k)))%Z).
 { assert (Ef:S (finalK k)-1=finalK k) by lia. rewrite Ef in Zr. exact (lin3w11_rows.row_zero k 0 _ _ (finalK k) K R Zr). }
 unfold lin3w07_pair.secondEnds0. cbv zeta. fold k. split;[clear -EF V2 G;lia|].
 unfold lin3e728_guard.endsFit. cbv zeta.
 split;[pose proof (Nat.div_le_lower_bound (horizonX k) 2 2 ltac:(lia) ltac:(lia));lia|].
 split;[|exact Lv].
 pose proof (regPL k 2 ltac:(lia)) as Sz. pose proof (lin3e318_ratio.toll_ratio _ Sz) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 change (dP (secondD k)) with (PL k 2) in *. lia.
Qed.
Lemma wide_sides n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=pK k)%Z -> lin3i45_band.wideFour k q ->
 2*(18+4*q)+12<=cntA (S n) false /\ 4<=turnsLeft (S n) (lin3e705_gate.tailPairs q) /\
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q).
Proof.
 intros k q Ek Pk W. assert (K7:7<=k) by lia.
 pose proof (lin3w01_gen.trail_count n z Ek) as Rm. fold k q in Rm.
 split;[exact Rm|]. split;[|exact (lin3w13_rootg.zero_wide k K7 Pk W)].
 destruct (lin3v06_coarse.coarse_turn n z Ek) as (R4 & _). cbv zeta in R4. fold k q in R4.
 assert (Q:16<=4^(5+z)) by (change 16 with (4^2);apply Nat.pow_le_mono_r;lia).
 destruct (lin3e705_end.turns_spec (S n) (lin3e705_gate.tailPairs q) ltac:(clear -Rm;unfold lin3e705_gate.tailPairs;lia)) as (E1 & E2).
 unfold lin3e705_gate.tailPairs in *.
 assert (Lc:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;match goal with |- context [if ?b then _ else _] => destruct b end;lia).
 clear -R4 E2 Lc Q. lia.
Qed.
Local Notation vK k := (returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation rowsPrem n z fo yhi ws := (lin3w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn (level n)) (PK (level n)+4)
  (21+botMg (vK (level n)))%Z (botFront FE (vK (level n))) fo yhi ws).
Theorem child_step_wide2 n0 z X F U2 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ex7_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 lin3e785_join.entryPrices k z Inner -> rowsPrem n z fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Pk W Sg First C12 M2 EX EF T G EP Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (wide_sides n z Ek Pk W) as (Rm & U4 & Ln).
 destruct (second_only n X F U2 K7 EX EF T G) as (_ & St & S2 & SE).
 assert (C1:32<=PK k+4) by (pose proof (pk_big k K7);lia).
 exact (lin3w37_chain.child_step_wideG n0 z (2*P+6) fo ws yhi src Ek K4 Z1 EP S2 (or_introl First) W Rm U4 Ln Sg
   (child_root_twoH n (PK k+4) K7 First C12 M2) St SE Rows Start Nx).
Qed.
Theorem child_step_wide3 n0 z X F U2 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ex7_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 lin3e785_join.entryPrices k z Inner -> rowsPrem n z fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Pk W Sg First C12 M3 Cq EX EF T G EP Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (wide_sides n z Ek Pk W) as (Rm & U4 & Ln).
 destruct (second_only n X F U2 K7 EX EF T G) as (_ & St & S2 & SE).
 assert (C1:32<=PK k+4) by (pose proof (pk_big k K7);lia).
 exact (lin3w37_chain.child_step_wideG n0 z (3*P+7) fo ws yhi src Ek K4 Z1 EP S2 (or_introl First) W Rm U4 Ln Sg
   (child_root_threeH n (PK k+4) K7 C1 First C12 M3 Cq) St SE Rows Start Nx).
Qed.
Lemma rows_numbers n z X F U2 U3 U4 us : let k:=level n in let q:=lastTurn k in
 k=z+7 -> 7<=k -> (Z.of_nat z<=1000000)%Z -> pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 rowsPrem n z (lin3v23_rowt.rowsFront4 (botFront FE (vK k)) (lin3f34_entry.rearRows k z)) (lin3v22_cap.yhiOf n z) (lin3f34_entry.rearRows k z).
Proof.
 intros k q Ek K7 Zc EX EF T Ct Last. apply lin3w37_chain.rows_paidW. pose proof (botMg_bound (vK k)) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) Ek ltac:(fold k q;lia)) as LF.
 exact (lin3v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) (21+botMg (vK k))%Z (botFront FE (vK k)) Ek ltac:(lia) LF Zc
   (lin3ex7_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last)).
Qed.
Theorem child_level_step_wide2 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (2*P+6) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Pk W Sg First C12 M2 EX EF T Ct G Last Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3ex7_c_w12_level.parts k z X F U2 U3 U4 us K7 Ek T) as (Cut & _).
 exact (child_step_wide2 n0 z X F U2 _ _ _ src Ek K4 Z1 Pk W Sg First C12 M2 EX EF Cut G (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T)
   (rows_numbers n z X F U2 U3 U4 us Ek K7 Zc EX EF T Ct Last) Start Nx).
Qed.
Theorem child_level_step_wide3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> (64<=pK k)%Z -> lin3i45_band.wideFour k q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Pk W Sg First C12 M3 Cq EX EF T Ct G Last Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3ex7_c_w12_level.parts k z X F U2 U3 U4 us K7 Ek T) as (Cut & _).
 exact (child_step_wide3 n0 z X F U2 _ _ _ src Ek K4 Z1 Pk W Sg First C12 M3 Cq EX EF Cut G (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T)
   (rows_numbers n z X F U2 U3 U4 us Ek K7 Zc EX EF T Ct Last) Start Nx).
Qed.
End WidthS.
