From BusyCoq Require Helper TM.
From L3 Require lin3e115_e2.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3e96_ind lin3b1_jump lin3r20_round.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e190_merge lin3c3_marker lin3e204_room lin3e197_span lin3e216_room lin3e361_end lin3e136_gap lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e209_supply lin3e209_drop lin3e203_ret lin3e36_resK lin3e213_pair lin3e115_entry lin3e83_law lin3e214_rear lin3e216_gap lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e360_range lin3e361_credit lin3e360_next lin3e360_drop lin3e361_merge lin3e361_train lin3e360_open lin3e360_pair lin3h03_start lin3h03_near lin3e360_gap lin3e365_bound lin3e137_cnt lin3e219_value lin3e221_place lin3e221_loop lin3e368_origin lin3h04_contact lin3e93_sweep lin3h04_return lin3h05_value.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma irr_rear3 n g x y V u c r :
 let ka:=S (S n)+2 in let p:=P0K ka in
 4<=i0K ka ->
 (4*power (tsize p)<=Z.of_nat y<=3*p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (0<=backI (PbK ka) (atV ka 1) x)%Z ->
 (0<=V<=p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z -> c<=4 ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 exists Y H,
 (p4 (countT ka)<=Z.of_nat Y<=p4 (lin3e216_five.height ka))%Z /\
 lin3e218_space.slack (lin3e218_return.depth n) H /\
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
   lin3e218_space.slack z2 H) /\
 mk6 *> irrBack n g x y V u c r = rearPair n Y H r /\ H<=g.
Proof.
 intros ka p I (Y & Y1) X WV U C Room.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (rear_bound ka 1 x y u c K I Y U) as Z.
 pose proof (lin3e216_gap.gap_ceiling ka 1 x y u c K I C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room n))) as D2.
 change (3*p4 (S (lin3e203_parent.sizeV (t0 n)))<=p4 (lin3e216_five.height ka))%Z in D2.
 exists (lin3e209_drop.afterV ka 1 x y u c).
 exists (remains (lin3e203_parent.sizeV (t0 n)) V (g-lin3e201_law.needed (t0 n))).
 split;[split;[exact Z|lia]|]. split.
 - exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) (Nat.le_add_r _ _) Room (proj2 WV)).
 - split;[|split;[reflexivity|]].
   + intros z2 S2 A2.
     exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) S2 A2 (proj2 WV)).
   + pose proof (four_pos (S (lin3e203_parent.sizeV (t0 n)))) as P4. destruct WV as [V0 _].
     unfold lin3e203_ret.remains,lin3e136_gap.gdead. clear - P4 V0. lia.
Qed.
Theorem irr_exact3 n Fb g r src a nn :
 let ka:=S (S n)+2 in
 i0K ka+a=7 -> a<=1 -> fitsK ka nn -> a+4<=nn ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 irr_started n Fb g r src ->
 exists e b Y Hh,
 let z:=lin3e218_return.depth n in let V:=contactV n e b Y in
 let m:=count0 z V (contactB n e b Y) in
 ((0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\
  (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) /\
  (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z) /\
 exists c, src -[tm]->+ c /\ (3*p4 z<=Z.of_nat m)%Z /\
 slot n true 4 0 (Returned m) (Lres (S n) Fb) (frozen0 z (residue0 z V Hh) r) c.
Proof.
 intros ka I A F N Room (x & y & V & u & c & v & Yb & X & W & U & Bc & C4 & (Lo & Hi) & Run).
 fold ka in Yb,X,U,Bc,Lo,Hi,Run.
 assert (H:3<=ka) by (unfold ka;lia). assert (J:6<=i0K ka) by lia.
 set (p:=P0K ka) in *.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (tsize p))
     ltac:(unfold baseE,tsize,p;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (early_descent ka 5 v H J Fund)
   as (j & s & b & Bj & Cj & (S1 & S1b) & (Eb & Lb) & T).
 pose proof (left_ceiling ka 5 j v H J Cj) as Ceil.
 assert (Bb:(Z.of_nat b<=3*p4 (S (tsize p)))%Z) by (fold ka p;lia).
 pose proof (proj1 (early_bounds ka 5 j H J Bj)) as L. rewrite <-S1 in L.
 destruct (next_base ka nn a s H F ltac:(lia) L) as ((U1 & _) & Next).
 rewrite S1 in U1. rewrite I in Next.
 destruct (one_paid ka nn 5 a j s H J (eq_sym I) F ltac:(lia) Bj Cj S1 U1)
   as (e & G & (Lo1 & _) & _ & Fresh).
 pose proof (PZ ka H) as Pg. pose proof (lZ ka H) as Lg.
 assert (Se:short_space (PK ka) e).
 { pose proof (four_pos (P0K ka)).
   split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound _ _ _ _ _ H J Bj F N). }
 destruct (irr_rear3 n g x y V u c r ltac:(fold ka;lia) Yb X W U C4 Room)
   as (Y & Hh & (Y0 & Y1) & Sl & Sl2 & Rear & Hg).
 fold ka in Y0,Y1.
 set (X0:=Z.to_N (tok1 ka (i0K ka+a))).
 set (l:=from_index (S n) Fb 9).
 assert (Bs:(p4 (S (PK ka))+12*Z.of_nat (sizeE (PK ka))<=Z.of_nat b<=3*p4 (S (countT ka)))%Z).
 { split;[|exact Bb].
   replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia).
   pose proof (lin3e38_lvk.p4_lin (S (PK ka)) ltac:(unfold PK;lia)) as Lin.
   rewrite <-p4_eq in Lin. unfold sizeE,tailSize. lia. }
 destruct (short_contact n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as ((Res & _) & Cont).
 fold ka in Cont.
 set (m:=count0 (lin3e218_return.depth n) (contactV n e b Y) (contactB n e b Y)).
 assert (M:(3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z).
 { destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
   pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
   unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
   change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
   assert (K5:5<=lin3e218_return.depth n) by (unfold lin3e218_return.depth,lin3e203_parent.sizeV;lia).
   pose proof (lin3e38_lvk.p4_lin _ K5) as Up. rewrite <-p4_eq in Up.
   unfold m,count0,bias,normal,width0. cbn [baseF tlen tc length]. lia. }
 exists e,b,Y,Hh. cbv zeta. fold m. split.
 { pose proof (contact_value n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as Vp.
   split;[exact Vp|]. split;[|split;[exact Res|split;[exact Sl2|]]].
   - exact (contact_count n e b Y Se (proj2 Bs) Y1 Vp).
   - destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
     pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
     unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
     change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
     pose proof (lin3e213_contact.base_range (width0 (lin3e218_return.depth n))) as Br.
     pose proof (four_pos (lin3e218_return.depth n)) as P4.
     unfold residue0,free0. clear - Gn Br P4 Hg. lia. }
 exists (contactOut n e b Y l X0 Hh r).
 split.
 - eapply progress_trans;[exact Run|].
   rewrite take_pair by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
   eapply progress_trans;[exact (T _ _)|].
   rewrite seven_pair.
   eapply progress_trans;[exact (Next _ _)|].
   pose proof (Fresh l (lin3e197_span.behind (baseE ka) b (mk6 *> irrBack n g x y V u c r))) as Q.
   unfold freshAt in Q.
   eapply evstep_progress_trans;[exact Q|].
   rewrite Rear.
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia).
   unfold near in Cont. unfold btoks in Cont. cbn [flat_map app] in Cont.
   unfold X0 in Cont. rewrite Z_N_nat in Cont. exact Cont.
 - split;[exact M|].
   assert (C9:9<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
     by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
   unfold slot. change (level n) with ka.
   assert (Pb:pairBase ka true 4=a) by (unfold pairBase,firstIndex,origin;lia).
   rewrite Pb.
   split;[unfold firstIndex,origin;lia|]. split;[lia|].
   split;[split;[|intros j0 B0;lia]|split].
   + pose proof (lin3e115_e2.tok1_ge ka nn H F a ltac:(lia)). unfold i4K. lia.
   + exact (train_funds n m M).
   + unfold walking,contactOut,returned0,restAt,l,from_index,firstIndex,origin,i4K.
     replace (cntA (S n) true-2*4) with (cntA (S n) false-9) by lia.
     reflexivity.
Qed.
