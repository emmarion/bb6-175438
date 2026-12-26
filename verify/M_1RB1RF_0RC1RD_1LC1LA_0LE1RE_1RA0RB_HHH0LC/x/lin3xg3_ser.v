(* lin3xg3_ser (written by work/lin3xg3/gen_stop.py): the last series after the FOURTH merge when that merge falls into its switch child: wait one more than on the lift route (twin of lin3x07_sser.series_shortO at pair four) *)
From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_loop lin3e224_class lin3e227_relay lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e705_price lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_tight lin3f11_trail lin3f11_walk lin3h05_origin lin3h94_fold lin3h94_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e224_class lin3f01_tight.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
From L3 Require Import lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin lin3e224_class lin3e227_relay.
Local Open Scope nat_scope.
Theorem series_switchO o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let t0:=S (S d) in let t:=S t0 in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 enables ka (j+6) t0 -> ~mergeOK ka (j+6) t0 -> (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+6) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=160*Yq ka i (2+t))%Z) /\ valOKh ka (j+6) (2+t0).
Proof.
 intros ka m k j d h t0 t a u i L Room2 [_ En] NoPay Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+6 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,t0,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+6) (2+t0)) by (apply V0;unfold t0;lia).
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t,t0;lia).
 assert (P160:(2^pK ka<=160*Yq ka (j+6) (2+t0))%Z).
 { pose proof (proj2 (merge_amount ka (j+6) t0 K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+t0)) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (2+t0) ltac:(lia)
   ltac:(unfold lin3e134_tok.expZ;unfold t0;lia)) as Y1.
 change (S (2+t0)) with (2+t) in Y1.
 assert (P2:(2^pK ka<=160*Yq ka i (2+t))%Z) by (rewrite Ei;lia).
 split;[|split;[exact (conj A4 (conj X (conj Ex P2)))|exact V]].
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold firstCount. exact (count_room ka i t _ _ v B D ltac:(unfold t;lia) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { rewrite Ei. replace (t+1) with (2+t0) by (unfold t;lia). exact En. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
