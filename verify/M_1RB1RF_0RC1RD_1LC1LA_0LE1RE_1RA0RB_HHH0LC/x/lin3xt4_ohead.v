From L3 Require lin3w26_lean lin3e123_chk lin3e134_fast lin3e134_tok lin3e137_cnt lin3e220_choice lin3e220_merge lin3e221_loop lin3e224_class lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e42_fast lin3e478_gen lin3e478_ratio lin3e478_seed lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e722_cap lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_site lin3f01_tight lin3v04_gain lin3v09_head lin3v09_site lin3v21_cthree lin3v21_three lin3w02_s16gen lin3w24_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e134_tok lin3e137_cnt lin3e220_choice lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
(* lin3xt4_ohead: the CrossOne trail head is LEAN when R > 15/4 (R = X/y, X = 2^pK, y = measured k q; CrossOne is X <= 5 y).
   Twin of lin3w26_lean.lean_head (CrossThree) at the CrossOne indices: h = 18+4q, t = d = 3+2(q+2), i = j-2.  Level a variable, any route. *)
Section One.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (7<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne.
Lemma one_low : 2^pK k<=5*lin3e699_pin.measured k q.
Proof.
 pose proof Stop as S0. unfold lin3e787_stop.chooseStop in S0. cbv zeta in S0.
 repeat (match type of S0 with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). lia.
Qed.
Lemma one_prices : let M:=lin3e699_pin.measured k q in
 256*Yq k (j-2) (2+d)=M /\ 256*Yq k (j-2) (2+d)=1021*Yq k (j-2) (1+d) /\
 expOK (j-2) (2+d) /\ (2<=j)%nat /\ (i0K k+(trailIndex k (18+4*q)-2)=j-2)%nat.
Proof.
 intro M.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & _ & _ & Ei & _). fold j in Ei,J,I0. fold d in E.
 replace (18+4*q+0)%nat with (18+4*q)%nat in Ei by lia.
 assert (U:Yq k j (2+d)=M) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_i2 k K (j-2) (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
 replace (j-2+2)%nat with j in A by lia.
 pose proof (lin3e134_tok.Yq_j1 k K (j-2) (1+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B. change (S (1+d)) with (2+d)%nat in B.
 split;[lia|]. split;[lia|]. split;[unfold expOK;lia|]. split;lia.
Qed.
Theorem lean_head_one : 15*lin3e699_pin.measured k q<4*2^pK k -> lin3v21_three.leanHead n (18+4*q) d.
Proof.
 intro Edge. pose proof one_low as Up. destruct one_prices as (Y1 & Y2 & Ex & J2 & Ix). cbv zeta in Y1,Y2.
 pose proof (lin3f01_site.last_room n K7) as N0. fold k in N0. fold q in N0.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & _).
 replace (18+4*q+0)%nat with (18+4*q)%nat in A4,Xa by lia.
 unfold lin3v21_three.leanHead. cbv zeta. fold k.
 set (m:=S n) in *. set (h:=(18+4*q)%nat) in *. set (a:=trailIndex k h) in *. set (u:=turnsLeft m h) in *.
 set (i:=(j-2)%nat) in *.
 assert (Em:(m+3)%nat=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h ltac:(unfold h;lia)) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=(i+2+2*u+leftCount m)%nat) by (unfold i,j,firstIndex,origin in *;lia).
 pose proof (align_last m i u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by lia.
 pose proof (lin3w26_lean.count_above k i d _ _ v B D ltac:(unfold d;lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i d _ _ v B D Ex H ltac:(lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with d by lia.
 destruct (lin3w26_lean.price_split k i d (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
End One.
