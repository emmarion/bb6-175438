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
From L3 Require lin3xm8_room lin3xm8_facts lin3w24_room lin3v21_four lin3v21_fser lin3h96_gap lin3i09_gate lin3f16_price lin3f14_gap lin3f12_gap lin3f13_dead lin3x04_stop lin3e227_relay lin3e221_blocks lin3xu6_ser lin3xu6_route.
From L3 Require Import lin3e709_render lin3xu6_route.
(* lin3xu6_exit: the two laws at the machine's own stops, for any Route false n (pinch, fold, child).
   twoLeanS / fourLeanS: the stop and the lean band 15/4 < R <= 60/13 (R = 2^pK/(1021 y) at CrossTwo, 2^pK/(256*1021^2 y) at CrossFour, y = measured k q).
   two_exit_route: the pass of CrossTwo ends KV with head digit x, residue 3;  four_exit_route: CrossFour ends K1 with 1-x, residue 3. *)
Definition twoLeanS (k:nat) : Prop := let q:=lastTurn k in let y:=lin3e699_pin.measured k q in
 chooseStop k q=CrossTwo /\ (15*1021*y<4*2^pK k)%Z /\ (13*2^pK k<=60*1021*y)%Z.
Definition fourLeanS (k:nat) : Prop := let q:=lastTurn k in let y:=lin3e699_pin.measured k q in
 chooseStop k q=CrossFour /\ (15*256*1021*1021*y<4*2^pK k)%Z /\ (13*2^pK k<=60*256*1021*1021*y)%Z.
Theorem two_exit_route n (RT:Route false n) rear h a t g R Fb :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 7<=k -> twoLeanS k -> lin3f01_site.tailData n q rear CrossTwo h a t g R ->
 h=19+4*q /\ t=S (3+2*(q+2)) /\ rt_land RT Fb h a t g R (deadP RT (turnsLeft m h) t 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q K7 (Stop & Lo & Hi) TD. fold k in q. fold q in Stop,Lo,Hi.
 pose proof (lin3xm8_room.lean_roomTwo n K7 Stop Hi) as Lr. unfold lin3xm8_room.leanRoomTwo in Lr. cbv zeta in Lr. fold k q in Lr.
 destruct (lin3xm8_facts.two_facts n (k-7) ltac:(fold k;clear -K7;lia) Stop) as (Room & Cnt & Gt & En & _ & _). fold k q in Room,Cnt,Gt,En.
 pose proof (lin3x04_stop.turns_any n (k-7) (19+4*q) ltac:(fold k;clear -K7;lia) ltac:(fold k q;clear;lia)) as U4. cbv zeta in U4.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as (Wb & Wr).
 assert (Ej:firstIndex false (18+4*q)=lin3e227_relay.nextEight (20+8*q+8)) by (unfold firstIndex,origin,lin3e227_relay.nextEight;clear;lia).
 assert (Ed:3+2*(q+2)=lin3e227_relay.twoExtra (S (S (3+2*q)))) by (unfold lin3e227_relay.twoExtra;clear;lia).
 rewrite <-Ej,<-Ed in Wb,Wr.
 set (d:=3+2*(q+2)) in *. set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *. set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=S (18+4*q)) by (clear -Hh;lia). assert (Hg':g=L6K k) by (rewrite Hg;apply lin3f12_gap.six_gap). clear Hg Hh.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 replace (18+4*q+1) with (S (18+4*q)) in A4,Xa,Ei by (clear;lia). rewrite <-Eh in A4,Xa,Ei,Lr. rewrite <-Ea in A4,Xa,Ei,Lr.
 assert (Ii:i0K k+(a-2)=j) by (clear -Ei;lia).
 assert (N:2*h+4<=cntA m false) by (clear -Eh Cnt;unfold m;lia).
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_j1 k K j (2+d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B0. change (S (2+d)) with (2+S d) in B0. rewrite U in B0.
 split;[clear -Eh;lia|]. split;[exact Ht|].
 rewrite <-Ht in Lr,B0. subst g.
 assert (X1:expOK (i0K k+(a-2)) (2+t)) by (rewrite Ii,Ht;unfold expOK;clear -E;lia).
 assert (X2:(960*Yq k (i0K k+(a-2)) (2+t)<2^pK k)%Z) by (rewrite Ii;clear -B0 Lo;lia).
 assert (X3:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z) by (rewrite Ii;clear -B0 Hi;lia).
 destruct (lin3xu6_ser.series_lean_at n h a t (L6K k) K A4 Xa N ltac:(clear -Ht;unfold d in Ht;lia) X1 X2 X3 (N.le_refl _) Lr) as (Ser & T14).
 pose proof (dead_route false n RT Fb h a t (N.of_nat w) R Rr A4 Xa N) as T. cbv zeta in T. rewrite Wr in T.
 apply T;clear T.
 - clear -Ht. lia.
 - destruct (turns_spec m h N) as (_ & L). unfold firstIndex,origin in Xa. change (lin3h94_tail.turnsLeftO false (S n) h) with (turnsLeft m h). unfold j,firstIndex,origin in Ii. unfold d in Ht. fold m. clear -L Xa Ii Ht A4. lia.
 - replace h with (19+4*q) by (clear -Eh;lia). exact U4.
 - exact Ser.
 - exact T14.
 - exact Lr.
 - fold k. rewrite nat_N_Z. destruct (lin3e707_token.large_scale k K) as (_ & B1 & B2). pose proof (lin3e216_room.compare_p4 (PK k) (upperP k) ltac:(unfold upperP,Pnx;clear;lia)) as B3. clear -Wb B1 B2 B3. lia.
 - rewrite HR. exact (lin3f13_dead.dead_render k w Rr).
Qed.
Theorem four_exit_route n (RT:Route false n) rear h a t g R Fb :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 7<=k -> fourLeanS k -> lin3f01_site.tailData n q rear CrossFour h a t g R ->
 h=21+4*q /\ t=S (S (3+2*(q+2))) /\ rt_land RT Fb h a t g R (wordP RT (turnsLeft m h) t 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q K7 (Stop & Lo & Hi) TD. fold k in q. fold q in Stop,Lo,Hi.
 pose proof (lin3w24_room.lean_room n K7 Stop Hi) as Lr. unfold lin3v21_four.leanRoomFour in Lr. cbv zeta in Lr. fold k q in Lr.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold k q in Room. pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
 pose proof (lin3w48_c_w24_fold.turns_four3 n (k-7) ltac:(fold k;clear -K7;lia)) as U4. unfold lin3v16_four.uFour in U4. fold k q in U4.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 set (d:=3+2*(q+2)) in *. set (j:=firstIndex false (18+4*q)) in *.
 pose proof (stop_exact k q K7 eq_refl) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;clear;lia). fold d in Pay2,Three.
 destruct (lin3f14_gap.cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 destruct (lin3f16_price.rear_price k q s mm K7 eq_refl (proj1 Room) Stop CD) as ((Bc & Clo & Chi) & Rs).
 cbv zeta in Bc,Clo,Chi,Rs. fold j d in Bc,Clo,Chi,Rs.
 set (w:=lin3e222_pair.produced k j d) in *. set (cr:=lin3e223_cycle.cycleRear k j d (lowerGap k j d (bigToken s mm))) in *.
 set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). clear -X. lia. }
 assert (Eh:h=18+4*q+3) by (clear -Hh;lia). assert (Hg':g=L6K k) by (rewrite Hg;apply lin3f12_gap.six_gap). clear Hg Hh.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 rewrite <-Eh in A4,Xa,Ei,Lr,U4. rewrite <-Ea in A4,Xa,Ei,Lr.
 assert (Ii:i0K k+(a-2)=j+4) by (clear -Ei;lia).
 assert (N:2*h+4<=cntA m false) by (clear -Eh Cnt;unfold m;lia).
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_j1 k K j (2+d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B0. change (S (2+d)) with (2+S d) in B0. rewrite U in B0.
 pose proof (lin3e134_tok.Yq_i2 k K j (2+S d) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as A0.
 pose proof (lin3e134_tok.Yq_i2 k K (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as A1. replace (j+2+2) with (j+4) in A1 by (clear;lia).
 pose proof (lin3e134_tok.Yq_j1 k K (j+4) (2+S d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B1. change (S (2+S d)) with (2+S (S d)) in B1.
 split;[clear -Eh;lia|]. split;[exact Ht|].
 rewrite <-Ht in Lr,B1. subst g.
 assert (X1:expOK (i0K k+(a-2)) (2+t)) by (rewrite Ii,Ht;unfold expOK;clear -E;lia).
 assert (X2:(960*Yq k (i0K k+(a-2)) (2+t)<2^pK k)%Z) by (rewrite Ii;clear -B0 A0 A1 B1 Lo;lia).
 assert (X3:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z) by (rewrite Ii;clear -B0 A0 A1 B1 Hi;lia).
 destruct (lin3xu6_ser.series_lean_at n h a t (L6K k) K A4 Xa N ltac:(clear -Ht;unfold d in Ht;lia) X1 X2 X3 (N.le_refl _) Lr) as (Ser & T14).
 pose proof (word_route false n RT Fb h a t (N.of_nat w) (N.of_nat cr) R Rr A4 Xa N) as T. cbv zeta in T. fold k in T. rewrite Rs in T.
 destruct (lin3e707_token.large_scale k K) as (Big & B2 & B3).
 pose proof (lin3e216_room.compare_p4 (PK k) (upperP k) ltac:(unfold upperP,Pnx;clear;lia)) as B4. pose proof (lin3e216_room.compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;clear;lia)) as B5.
 apply T;clear T.
 - clear -Ht. lia.
 - destruct (turns_spec m h N) as (_ & L). unfold firstIndex,origin in Xa. change (lin3h94_tail.turnsLeftO false (S n) h) with (turnsLeft m h). unfold j,firstIndex,origin in Ii. unfold d in Ht. fold m. clear -L Xa Ii Ht A4. lia.
 - exact U4.
 - exact Ser.
 - exact T14.
 - exact Lr.
 - fold k. rewrite nat_N_Z.
   assert (S4:(p4 (lin3e213_pair.sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
   { unfold lin3e213_pair.sizeM,lin3e20_zone.PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by (clear;lia). rewrite !lin3e123_tg.p4_addZ. reflexivity. }
   pose proof (lin3e216_room.compare_p4 (lin3e213_pair.sizeM k) (upperP k) ltac:(unfold lin3e213_pair.sizeM,lin3e20_zone.PEof,upperP,Pnx;clear;lia)) as Us.
   assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear -B2 B3;lia).
   clear -G1 G2 S4 Us AA B2 B3. lia.
 - exact Wr.
 - exact Bc.
 - fold k. clear -Clo Chi B5. lia.
 - rewrite HR. rewrite <-(lin3f15_child.older_item k cr Rr). exact (lin3f13_dead.dead_render k w _).
Qed.
