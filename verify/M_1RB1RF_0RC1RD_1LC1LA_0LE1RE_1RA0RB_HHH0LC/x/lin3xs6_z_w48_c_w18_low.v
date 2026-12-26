(* lin3xs6_z_w48_c_w18_low: lin3w48_c_w18_low WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w48_c_w18_low. *)
From L3 Require lin3e227_upper lin3e316_wide lin3e38_lvl lin3e41_fin lin3e41_tow lin3e437_six lin3e554_source lin3e570_row lin3e573_order lin3e579_age lin3e652_bound lin3e653_start lin3e659_bound lin3e665_align lin3e668_law lin3e671_law lin3e695_edge lin3e695_turn lin3e716_iter lin3e725_tag lin3e786_ready lin3e786_switch lin3e786_test lin3e83_law lin3e9_inv lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f56_lean lin3f58_keep lin3h95_scale lin3h97_row lin3h97_scan lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v18_second lin3v18_slot lin3w03_size lin3xs6_z_w03_size lin3w11_rows lin3w12_guards lin3xs6_z_w12_guards lin3w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w17_two lin3w48_c_w18_two.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e570_row lin3e725_tag.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch lin3e83_law.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_turn.
From L3 Require Import lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3f56_lean lin3e716_iter lin3e665_align lin3e695_turn lin3e725_tag lin3e41_fin lin3e695_edge lin3f58_keep lin3e653_start.
From L3 Require Import lin3e725_tag lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3w48_c_w18_low.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation finalK k := (finalCall (lin3e671_law.rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Opaque lin3w48_c_w11_tests.safeT lin3w48_c_w11_tests.highT lin3w48_c_w11_tests.zeroT lin3w48_c_w18_two.over3T lin3w48_c_w17_two.underT.
Theorem odd_free k X F U2 mg fr : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> oddT k X F U2=true ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3xs6_z_w12_guards.freeAt mg (lin3v18_second.secondLow k) (fr,3) (lowFront (slotOf U2),3).
Proof.
 intros K EX EF T R0 R1. destruct (odd_facts k X F U2 K EX EF T) as (E2 & Toll & _ & Od & Ok & J & Big & Pd & Ma & Mb).
 set (m:=S (finalK k)).
 assert (Mb':0<wideMarker (secondD k) (initialUpper k) (m-1)) by (replace (m-1) with (finalK k) by (unfold m;lia);exact Mb).
 destruct (low_form k m K Od Big ltac:(unfold m;lia) (proj1 (Ok Od)) Pd Ma Mb') as (Rk & Gd & Pf & Sv).
 assert (Pos:0<lin3e716_iter.savedCount (secondD k) (initialUpper k) (S (horizonX k)) (S (horizonX k)/2) (m-S (horizonX k))) by (rewrite Sv;exact Mb').
 assert (N9:9<=horizonX k) by lia.
 destruct (lin3w48_c_w12_level.slot_at _ _ E2 N9) as (Sl & Es).
 assert (Y:(0<=rowPrice (secondD k) (initialUpper k) (horizonX k)<=AP (dP (secondD k)))%Z) by exact (conj (lin3v18_slot.price_nonneg k K) (proj1 (Ok Od))).
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (lin3v18_second.lowSlot k)=(lowFront (slotOf U2),3)).
 { assert (Two:slotOf U2=0 \/ slotOf U2=2).
   { assert (H:forall a s,s<=3 -> (9+4*a+s) mod 2=1 -> s=0 \/ s=2).
     { clear. intros a s S M. replace (9+4*a+s) with (1+s+(4+2*a)*2) in M by lia. rewrite Nat.Div0.mod_add in M.
       destruct s as [|[|[|[|s]]]];cbn in M;lia. }
     rewrite Es in Od. exact (H _ _ Sl Od). }
   destruct Two as [E|E];rewrite E in Es |- *.
   - rewrite Nat.add_0_r in Es. exact (proj2 (lin3v18_slot.low_slot_none k _ K Es Y)).
   - exact (proj2 (lin3v18_slot.low_slot_word k _ K Es Y)). }
 unfold lin3xs6_z_w12_guards.freeAt,lin3v18_second.secondLow. cbv zeta. fold (finalK k). fold m.
 assert (Bg:lin3i42_link.botOKG (dP (secondD k)) (lin3f27_link.FE,3) (lin3v18_second.lowSlot k)) by exact (proj1 (lin3v18_slot.low_slot_odd k K Od Ok)).
 assert (J1:S (horizonX k)<m) by (unfold m;lia).
 exact (lin3xs6_z_w03_size.cut_gen mg _ _ _ m _ fr _ J1 Bg Fr
   (fun lo hi Lo Hi=>proj1 (lin3xs6_z_i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 J1 Rk Gd Pf Pos Bg Lo Hi))).
Qed.
