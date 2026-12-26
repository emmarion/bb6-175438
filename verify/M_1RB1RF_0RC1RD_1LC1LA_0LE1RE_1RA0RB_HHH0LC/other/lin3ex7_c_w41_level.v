From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e27_geo lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e555_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_last lin3e696_room lin3e699_bound lin3e699_guard lin3e705_end lin3e705_gate lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w14_facts lin3ex7_c_w37_level lin3ex7_pow lin3f27_link lin3f68_mark lin3i04_start lin3i22_rear lin3r_rules lin3v05_end lin3v06_coarse lin3v19_floor lin3v23_chain lin3v23_low lin3v23_rows lin3w01_gen lin3w27_under lin3w37_chain lin3w41_band lin3w41_head.
From L3 Require Import lin3e785_join lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e555_order lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e699_bound lin3e699_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e659_bound lin3e504_hist lin3e695_law lin3e696_last.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e137_cnt lin3e705_end.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f68_mark lin3f27_link.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Open Scope nat_scope.
Theorem zero_lift k : 7<=k -> (64<=pK k)%Z ->
 ((1000*lin3e555_order.gainAt lam2 (S (lastTurn k)) 0+31999)*Yq k 20 5*lin3i04_start.N1<=31999*(lin3i04_start.N2*2^pK k))%Z ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)).
Proof.
 intros K P H.
 pose proof (lin3w27_under.under_ap_sharp k (S (lastTurn k)) 0 K P ltac:(clear;lia) H) as A.
 pose proof (proj1 (lin3e699_bound.turn_spec k K)) as T. pose proof (lin3e696_room.room_past k _ K (lin3e671_law.root_date k K)) as Rm.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;clear -Rm T;lia|]. exact A.
Qed.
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
Local Notation vK k := (returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation rowsPrem n z fo yhi ws := (lin3w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn (level n)) (PK (level n)+4)
  (21+botMg (vK (level n)))%Z (botFront FE (vK (level n))) fo yhi ws).
Theorem child_step_full3 n0 z X F U2 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> lin3w41_band.liftFour k q ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) ->
 ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=3 -> C+4<=q ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ex7_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> (U2+4<=F)%Z ->
 lin3e785_join.entryPrices k z Inner -> rowsPrem n z fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 W Ln NF Fu C12 M3 Cq EX EF T G EP Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (lift_sides n z Ek) as (Rm & U4).
 destruct (lin3ex7_c_w37_level.second_only n X F U2 K7 EX EF T G) as (_ & St & S2 & SE).
 exact (lin3w41_head.child_step_liftF n0 z (3*P+7) fo ws yhi src Ek K4 Z1 EP S2 (or_intror (or_introl Fu)) W Rm U4 Ln
   (lin3w41_head.child_root_full3 n K7 NF Fu C12 M3 Cq) St SE Rows Start Nx).
Qed.
Theorem child_level_step_full3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> lin3w41_band.liftFour k q ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) ->
 ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=3 -> C+4<=q ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (3*P+7) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc W Ln NF Fu C12 M3 Cq EX EF T Ct G Last Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3ex7_c_w12_level.parts k z X F U2 U3 U4 us K7 Ek T) as (Cut & _).
 exact (child_step_full3 n0 z X F U2 _ _ _ src Ek K4 Z1 W Ln NF Fu C12 M3 Cq EX EF Cut G (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T)
   (lin3ex7_c_w37_level.rows_numbers n z X F U2 U3 U4 us Ek K7 Zc EX EF T Ct Last) Start Nx).
Qed.
End WidthS.
