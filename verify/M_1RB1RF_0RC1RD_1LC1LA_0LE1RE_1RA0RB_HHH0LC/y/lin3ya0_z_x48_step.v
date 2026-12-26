(* lin3ya0_z_x48_step: lin3x48_step, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e699_pin lin3e705_end lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3i09_last lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w14_stop lin3xs6_z_w14_stop lin3w24_rootg lin3w24_tight lin3xs6_z_w24_tight lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3x04_step lin3xs6_z_x04_step lin3x04_stop lin3xs6_z_x04_stop lin3x48_gstop lin3xs6_z_x48_gstop lin3x48_gtight lin3xs6_z_x48_gtight lin3x48_sexit lin3xs6_z_x48_sexit lin3x48_switch.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e699_guard lin3e699_pin.
From L3 Require Import lin3e705_end lin3e504_hist lin3e696_law lin3e695_law.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w24_tight lin3xs6_z_w24_tight lin3x48_gstop lin3xs6_z_x48_gstop lin3x48_gtight lin3xs6_z_x48_gtight.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3x48_step.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem child_stop_switch n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3x48_switch.switchTwo k q -> Nat.even (turnsLeft (S n) (20+4*q))=true ->
 rootFirst k (lin3e671_law.rootDate k) -> ~lin3w14_stop.tightRoot k ->
 childStopHG n (lin3x48_sexit.tdS n) (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 B Ue First Nt. assert (K7:7<=k) by lia.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek (le_n _)) as U4.
 refine (stopH_of_TG n _ _ _ First Nt (stopT_of_exitG n _ (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) _ First
   (lin3xs6_z_x48_sexit.trail_exit_switch n K7 K4 B Ue) U4)).
 apply (lin3i09_last.two_marker k q K7 eq_refl).
 destruct B as [X Y]. cbv zeta in X,Y.
 pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)).
 assert (M0:(0<=lin3e699_pin.measured k q)%Z) by lia.
 lia.
Qed.
Theorem child_step_switch3 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3x48_switch.switchTwo k q -> Nat.even (turnsLeft (S n) (20+4*q))=true -> ~lin3w14_stop.tightRoot k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> secondToll k=true ->
 secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C v Ek K4 Z1 Zc EP S2 RC B Ue Nt Rfi C12 C2 Cq3 St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (C0:33<=3*PK k+8<=4*PK k+9) by lia. assert (C1:32<=3*PK k+8) by lia.
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by lia.
 pose proof (lin3x48_sexit.site_law_switch n K7 K4 B) as Law.
 exact (child_step_gen4TG n0 z (lin3x48_sexit.tdS n) (20+4*q) (3*P+7) (3*PK k+8) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (child_stop_switch n z Ek K4 B Ue Rfi Nt) (child_root_threeH n (3*PK k+8) K7 C1 Rfi C12 C2 Cq3) St SE Dec Start Nx).
Qed.
Theorem child_level_step_switch3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3x48_switch.switchTwo k q -> Nat.even (turnsLeft (S n) (20+4*q))=true ->
 (tollL P<=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (C/2))%Z -> 12<=C -> C+3<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C Ek K4 Z1 Zc B Ue Toll C12 Cq3 M3 EX EF Tp T Ct Last Start Nx.
 assert (K7:7<=k) by lia.
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3w24_rootg.paid_odd k K7 Od Toll) as (First & Nt).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & St & S2 & Ends).
 exact (child_step_switch3 n0 z src Ek K4 Z1 Zc (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First) B Ue Nt
   First C12 M3 Cq3 St Ends (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
End WidthS.
