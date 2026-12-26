From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
From L3 Require lin3xt6_core lin3xt6_route lin3xp0_three lin3xp0_site lin3xp0_read lin3v16_threes lin3f15_child lin3h94_tail lin3h94_fold lin3e706_single lin3e712_rest lin3e220_choice lin3e223_token lin3e91_chain lin3e699_guard.
From L3 Require Import lin3xt6_core lin3xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require lin3xu9_walk lin3xh4_ser lin3h05_origin lin3e787_stop lin3e227_relay lin3e707_token lin3e714_reserve lin3e105_skel lin3m2_ahalf lin3e709_walk lin3f11_walk.
(* lin3xu9_route: THE READING BEHIND A CASCADE STOP, ONCE OVER lin3xt6_route.Route.  Behind the last whole head v stand the dropped markers vs (any number, none allowed), a gap g and the frozen word WOv(p+1), p = 2PK+2-length vs.
   drops_route: any trail whose series is whole (lin3f11_walk.seriesW), any origin, any route, either parity of the last turn.  The exit `dropsP` (K1, head digit 1 - rt_x, residue 3, size dropsW) does not mention the number of markers.
   merge_drops: the instance MergeTwo (length vs = 0 is lin3xu4_route.word_route). *)
Definition dropsW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition dropsP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (dropsW RT u t) 3 e.
(* what stands behind the head *)
Definition dropsRear ka (vs:list N) (g:N) p rest (R Rr:list run) :=
 p+length vs=2*PK ka+2 /\ P0K ka+1<=p /\ Forall (lin3e707_token.broad ka) vs /\ (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ lin3xu9_walk.wordPriceP ka p rest.
Theorem drops_route o n (RT:Route o n) Fb h a t v vs g p rest R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRear ka vs g p rest R Rr ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (dropsP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3xu9_walk.drops_walk (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest d0 Pj Pl X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg Wp D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold dropsP,dropsW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+(2*PK ka+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem merge_drops o n (RT:Route o n) Fb Q v vs g p rest R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S k) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeTwo -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> dropsRear ka vs g p rest R Rr ->
 rt_land RT Fb h a (S d) v (trailRuns (vs++[g]) R) (dropsP RT u (S d)) Rr.
Proof.
 intros ka k j d h a u L Room2 (_ & En & NoPay) U4 Pay Bv Rear.
 destruct (lin3xh4_ser.series_shortO2 o n Q v L Room2 En NoPay Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _) & _).
 cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
 pose proof (count_smallO o n) as Cs. fold ka in Cs.
 exact (drops_route o n RT Fb h a (S d) v vs g p rest R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear).
Qed.
