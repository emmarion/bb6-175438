(* lin3ya8_z_xu9_two: lin3xu9_two over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e20_zone lin3e525_bridge.
From L3 Require lin3e707_token.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e93_sweep.
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight.
From L3 Require lin3e707_token.
From L3 Require Import lin3e221_place lin3e224_rear lin3e223_cycle lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter.
From L3 Require lin3xu9_band lin3xu9_route lin3ya8_z_xu9_route lin3ya3_z_xt6_route lin3h96_series lin3e224_class.
From L3 Require Import lin3xu9_two.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
Local Opaque upperP.
Local Opaque freeAtO.
Local Opaque lin3xu9_band.high_window.
Theorem any_drops o n (RT:lin3ya3_z_xt6_route.Route o n) Fb Q v vs g p rest R Rr :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let u:=turnsLeftO o (S n) h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> dropStop ka j d -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> lin3xu9_route.dropsRear ka vs g p rest R Rr ->
 lin3ya3_z_xt6_route.rt_land RT Fb h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) R) (lin3ya8_z_xu9_route.dropsP RT u (S d)) Rr.
Proof.
 intros ka k j d h a u L Room2 [(Test & _)|((_ & Bad) & Band)] U4 Pay Bv Rear.
 - exact (lin3ya8_z_xu9_route.merge_drops o n RT Fb Q v vs g p rest R Rr L Room2 Test U4 Pay Bv Rear).
 - assert (K:3<=ka) by (unfold ka,level;lia).
   assert (Lg:lin3e224_class.largeExp ka j d).
   { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. destruct o;cbn [origin] in *;lia. }
   destruct (high_gate ka j d K Lg Bad Band) as (P5 & Cap).
   assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   destruct (series_high o n Q v L Room2 ltac:(fold ka j d;lia) Cap Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
   cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
   pose proof (lin3h96_series.count_smallO o n) as Cs. fold ka in Cs.
   exact (lin3ya8_z_xu9_route.drops_route o n RT Fb h a (S d) v vs g p rest R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear).
Qed.
