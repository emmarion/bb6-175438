From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3xs6_z_f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3e714_reserve lin3xs6_z_e714_reserve lin3f14_child lin3xs6_z_f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require lin3h94_tail lin3h94_fold.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
From L3 Require lin3ya8_z_xu9_walk lin3xh4_ser lin3h05_origin lin3e787_stop lin3e227_relay lin3e707_token lin3xs6_z_e714_reserve lin3e709_walk lin3f11_walk.
From L3 Require Import lin3xu9_route.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require lin3xw2_quad lin3ya5_lift lin3ya5_price lin3ya5_route lin3xw2_room lin3xw2_route lin3xx5_route lin3xx5_room lin3f15_child lin3e51_wakef.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation sideR := lin3ya5_route.sideR.
Local Notation quadP := lin3ya5_route.quadP.
(* lin3xx5_quad: lin3xw2_quad with the rung case under rungOKm: rearAnym, quad_route_anym, quad_land_anym; rear_m: lin3xw2_quad.rearAny is a case of rearAnym. *)
Definition rearAnym ka (b:bool) (vs:list N) (g:N) p rest (R Rr:list run) : Prop :=
 lin3ya5_lift.dropsRearB ka b vs g p rest R Rr \/ (vs=[] /\ p=2*PK ka+2 /\ lin3xx5_route.rungRearm ka b g rest R Rr).
Theorem quad_route_anym o n (RT:Route o n) Fb h a t v vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> rearAnym ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (quadP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv [Rear|(-> & _ & Rear)] RP RN.
 - exact (lin3ya5_route.quad_route o n RT Fb h a t v vs g p rest G0 R Rr A4 Xa Hc Ser U4 T1 Bv Rear RP RN).
 - exact (lin3xx5_route.rung_routem o n RT Fb h a t v g rest G0 R Rr A4 Xa Hc Ser U4 T1 Bv Rear RP RN).
Qed.
Theorem quad_land_anym o n (RT:Route o n) Fb Q v vs g p rest G0 R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S k))) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeFour -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> rearAnym ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a (S (S d)) v (trailRuns (vs++[g]) R) (quadP RT u (S (S d))) Rr.
Proof.
 intros ka k j d h a u L Room2 Test U4 Pay Bv [Rear|(-> & _ & Rear)] RP RN.
 - exact (lin3ya5_route.quad_land o n RT Fb Q v vs g p rest G0 R Rr L Room2 Test U4 Pay Bv Rear RP RN).
 - exact (lin3xx5_route.rung_landm o n RT Fb Q v g rest G0 R Rr L Room2 Test U4 Pay Bv Rear RP RN).
Qed.
(* rearAny of lin3xw2 is a case of rearAnym: 4^P0K >= rungMarg *)
Lemma rungOK_m ka b rest : 3<=ka -> lin3xw2_room.rungOK ka b rest -> lin3xx5_room.rungOKm ka b rest.
Proof.
 intros K (M4 & w & W & Hd & H5). pose proof (lin3xx5_room.marg_p4 ka K) as M. split;[exact M4|]. exists w. split;[exact W|]. cbv zeta in *.
 unfold lin3xw2_room.short_d in *. split;lia.
Qed.
Lemma rear_m ka b vs g p rest R Rr : 3<=ka -> lin3xw2_quad.rearAny ka b vs g p rest R Rr -> rearAnym ka b vs g p rest R Rr.
Proof. intros K [H|(E1 & E2 & A & B & C & D)];[left;exact H|right;split;[exact E1|split;[exact E2|exact (conj A (conj B (conj C (rungOK_m ka b rest K D))))]]]. Qed.
