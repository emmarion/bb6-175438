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
From L3 Require lin3xw2_room lin3xw2_walk lin3x07_fser lin3f15_child lin3e51_wakef lin3v20_tail4 lin3e308_test.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation lastSide := lin3e709_walk.lastSide.
(* lin3xw2_route: THE TWO FROZEN WORDS WITH TOO LITTLE ROOM, ONCE OVER lin3xt6_route.Route (over the base, no level cap): any origin, any route (head digit rt_x = 1 or 0), either parity of the last turn.
   rungW, rungP : the exit, KV, digit rt_x, residue 3.  Both are lin3ya5_route.quadW / quadP written out (convertible).
   rung_route   : any whole trail with one gap g before the short word WOv(2PK+3);  rung_land : the trail of a MergeFour stop. *)
Definition rungW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition rungP {o n} (RT:Route o n) u t (e:sst) := lin3xs6_z_e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (rungW RT u t) 3 e.
(* what stands behind the head: one gap, the short word on a rung of side b, the older word *)
Definition rungRear ka (b:bool) (g:N) rest (R Rr:list run) : Prop :=
 (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf /\ lin3xw2_room.rungOK ka b rest.
Theorem rung_route o n (RT:Route o n) Fb h a t v g rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> rungRear ka (lastSide (rt_f RT) u) g rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns ([]++[g]) R) (rungP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Bg & Rg & HR & Ro) RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3xw2_walk.rung_walk (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v _ g rest G0 d0 X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bg Rg Ro RP D0)
   as (w & obj & len & e & Step & W & M & Eq). rewrite RN in M.
 exists obj,len,e. split;[exact Step|]. split.
 - unfold rungP,rungW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem rung_land o n (RT:Route o n) Fb Q v g rest G0 R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S k))) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeFour -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> rungRear ka (lastSide (rt_f RT) u) g rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a (S (S d)) v (trailRuns ([]++[g]) R) (rungP RT u (S (S d))) Rr.
Proof.
 intros ka k j d h a u L Room2 Test U4 Pay Bv Rear RP RN. pose proof Test as (_ & _ & _ & En & NoPay).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line o n Q L) (j+6) (S (S d)) ltac:(clear;lia)) as V2.
 destruct (lin3x07_fser.series_liftO o n Q v L Room2 En NoPay V2 Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
 pose proof (count_smallO o n) as Cs. fold ka in Cs.
 exact (rung_route o n RT Fb h a (S (S d)) v g rest G0 R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear RP RN).
Qed.
