(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e112_to_e216_room b2_to_s3_walk d0_to_e18_cycle e101_to_i18_meter e111_conv_to_int e121_to_e202_path e122_to_i44_rear
 e134_to_i06_rear e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e326_to_e326_convert e331_to_e709_stage
 e37_to_e127_toti e56_to_e84_odd e708_to_v21_tight e83_to_e105_model e89_to_e493_accept e89_to_e701_range f10_to_f10_stage e131_to_f79_base.
From L3 Require lin3e105_skel lin3e108_l1s lin3e134_tok lin3e35_kap lin3e477_index lin3e76_gap lin3e93_sweep lin3h94_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e787_stop.
Import lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e134_tok lin3e221_blocks lin3e92_inv.
Local Open Scope Z_scope.
(* A turn is two equal halves, and each half makes three contacts: cross,
   cross, merge. The half is made when its merge is full, paid or not.
   Otherwise the register stops at the first contact that is refused: one
   of the crossings, or the merge, whose child is then shorter. So a stop is
   one of three contacts in one of two halves. *)
Inductive contact := Opening | Second | Shorter.
Definition halfMade k i t := enables k i t /\ lin3e223_cycle.mergeFull k (i+2) (S t).
Definition refusedAt k i t x := match x with
 | Opening=> ~enables k i t
 | Second=> enables k i t /\ ~enables k (i+2) (S t)
 | Shorter=> enables k i t /\ enables k (i+2) (S t) /\ ~lin3e220_merge.wide_band k (i+2) (2+S t)
 end.
Definition stopAt k i t (four:bool) x :=
 if four then halfMade k i t /\ refusedAt k (i+4) (S t) x else refusedAt k i t x.
Lemma enables_dec k i t : enables k i t \/ ~enables k i t.
Proof. unfold enables,lin3e92_crossz.valOK. lia. Qed.
Lemma half_cases k i t : halfMade k i t \/ exists x,refusedAt k i t x.
Proof.
 destruct (enables_dec k i t) as [A|A];[|right;exists Opening;exact A].
 destruct (enables_dec k (i+2) (S t)) as [B|B];[|right;exists Second;exact (conj A B)].
 destruct (Z_le_dec (15*(12*Z.of_nat (lin3e35_kap.PK k)+16+4*remT k (i+2) (2+S t))) (352*4^Z.of_nat (lin3e35_kap.PK k))) as [C|C].
 - left. exact (conj A (conj B C)).
 - right. exists Shorter. exact (conj A (conj B C)).
Qed.
Theorem turn_cases k i t : lin3e223_cycle.fullGates k i t \/ exists four x,stopAt k i t four x.
Proof.
 destruct (half_cases k i t) as [(A & B)|(x & R)];[|right;exists false,x;exact R].
 destruct (half_cases k (i+4) (S t)) as [(C & D)|(x & R)];[|right;exists true,x;exact (conj (conj A B) R)].
 left. replace (i+4+2)%nat with (i+6)%nat in D by lia. exact (conj A (conj B (conj C D))).
Qed.
Lemma stop_opens k i t four x : stopAt k i t four x -> four=true \/ x<>Opening -> enables k i t.
Proof.
 destruct four;[intros ((A & _) & _) _;exact A|].
 destruct x;cbn;[intros _ [E|E];[discriminate E|contradiction]|tauto|tauto].
Qed.
(* The second crossing and the merge of a half stand one pair behind the
   opening of the turn, or three pairs in the second half. *)
Definition pairSkip (four:bool) := if four then 3%nat else 1%nat.
Definition mergeHead (four:bool) m := S (m+pairSkip four).
Definition mergeAge (four:bool) d := (d+if four then 2 else 1)%nat.
Definition mergeIndex (four:bool) j := (j+2*pairSkip four)%nat.
Lemma stop_merge k j d four : stopAt k j d four Shorter -> let i:=mergeIndex four j in let t:=mergeAge four d in
 enables k i t /\ ~lin3e220_merge.wide_band k i (2+t).
Proof.
 unfold mergeIndex,mergeAge. destruct four;cbn [stopAt refusedAt pairSkip].
 - replace (j+2*3)%nat with (j+4+2)%nat by lia. replace (d+2)%nat with (S (S d)) by lia. exact (fun H=>proj2 (proj2 H)).
 - rewrite Nat.add_1_r. exact (@proj2 _ _).
Qed.
Lemma crossing_amount k i t : (3<=k)%nat -> valOKh k i (2+t) ->
 (enables k i t <-> 5*amount k i t<2^pK k).
Proof.
 intros K V. unfold enables.
 rewrite (cross_Y k K i (2+t) (valOKh_exp k K _ _ V)).
 fold (amount k i t). tauto.
Qed.
Lemma full_amount k i t : (3<=k)%nat -> valOKh k i (2+t) ->
 (lin3e220_merge.wide_band k i (2+t) <-> 75*amount k i t<11*2^pK k).
Proof. intros K V. exact (Price.full_or_short k i (2+t) K (valOKh_exp k K _ _ V)). Qed.
(* One comparison for each contact, in the amount y at the opening of the
   half. The second half has 256*1021 times the amount of the first. *)
Definition refusedPrice a y x := match x with
 | Opening=> a<=5*y
 | Second=> 5*y<a<=5*(1021*y)
 | Shorter=> 5*(1021*y)<a /\ 11*a<=75*(1021*y)
 end.
Definition halfAmount (four:bool) y := if four then 256*1021*y else y.
Lemma half_price k i t : (3<=k)%nat -> valOKh k i (2+t) -> expOK i (2+t) ->
 (halfMade k i t <-> 75*(1021*amount k i t)<11*2^pK k) /\
 forall x,refusedAt k i t x <-> refusedPrice (2^pK k) (amount k i t) x.
Proof.
 intros K V E. assert (V2:valOKh k (i+2) (2+S t)) by (unfold lin3e92_crossz.valOK in *;lia).
 pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as Pos.
 split;[|intros [ | | ]];cbn [refusedAt refusedPrice];unfold halfMade,lin3e223_cycle.mergeFull;
 rewrite !crossing_amount,?full_amount by assumption;rewrite ?(amount_next k i t K E);lia.
Qed.
Theorem stop_price k i t four x : (3<=k)%nat -> valOKh k i (2+t) ->
 (stopAt k i t four x <->
  (four=true -> 75*(1021*amount k i t)<11*2^pK k) /\ refusedPrice (2^pK k) (halfAmount four (amount k i t)) x).
Proof.
 intros K A. pose proof (four_valid _ _ _ A) as V. pose proof (valOKh_exp k K _ _ A) as E. destruct (three_amounts k i t K E) as (_ & C & _).
 destruct (half_price k i t K A E) as (M & R).
 destruct four;cbn [stopAt halfAmount].
 - destruct (half_price k (i+4) (S t) K ltac:(apply V;lia) ltac:(unfold expOK in *;lia)) as (_ & R2).
   rewrite M,(R2 x),C. tauto.
 - rewrite (R x). split;[intro H;split;[discriminate|exact H]|tauto].
Qed.
End lin3e787_stop.

Module lin3f01_enter.
Import lin3b2_rle lin3e221_blocks lin3e787_stop lin3e222_pair lin3e92_inv lin3e83_law.
Local Open Scope nat_scope.
(* The gap behind the root is the frozen part of a row at the size PK. *)
Lemma older_runs ka g Rr :
 den (lin3e20_zone.runsB (lin3e35_kap.PK ka) (Some (N.of_nat g)) Rr) 0inf=olderGap ka g (den Rr 0inf).
Proof.
 unfold lin3e20_zone.runsB,olderGap. rewrite lin3e17_ret.sRuns_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma cross_fail ka i t :
 3<=ka -> valOKh ka (i+2) (2+t) -> expOK i (2+t) -> ~enables ka (i+2) t ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z.
Proof.
 intros K V E Bad.
 pose proof (proj2 (crossing_amount ka (i+2) t K V)) as H.
 unfold lin3e308_gate.amount in H.
 rewrite (lin3e105_model.Yq_shift ka i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in H.
 destruct (Z_lt_le_dec (5*(256*Yq ka i (2+t))) (2^pK ka)) as [L|L];[exfalso;exact (Bad (H L))|lia].
Qed.
End lin3f01_enter.

Module lin3h94_placed.
Import lin3b2_rle lin3e37_lean lin3e108_l1s lin3e326_tokens lin3e368_origin lin3e92_inv lin3e35_kap lin3h94_tail lin3e20_zone lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem slot_trailO o m h t g l Rr c :
 let ka:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 1<=t -> valOKh ka i (t+1) ->
 slot m o h t g l (den Rr 0inf) c ->
 TrL ka a t (N.of_nat g) [] Rr (leftFrom ka a l) c.
Proof.
 intros ka a i T V (Floor & ->). fold ka.
 rewrite Nat2N.inj_add.
 apply (truncated_walk ka a t _ _ _ T V).
 rewrite (Nat.add_comm t 1%nat). exact Floor.
Qed.
Theorem placed_trailO o m h t w l Rr c :
 let ka:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 1<=t -> valOKh ka i (t+1) ->
 placed_slot m o h t w l (den Rr 0inf) c ->
 TrL ka a t (L6K ka) [] (runsA (PK ka) (Some (N.of_nat w)) Rr) (leftFrom ka a l) c.
Proof.
 intros ka a i T V Sl. rewrite <-lin3f12_gap.six_gap.
 apply (slot_trailO o m h t _ l _ c T V). rewrite denA_some,Nat2N.id. exact Sl.
Qed.
End lin3h94_placed.

Module lin3h96_stop.
(* A stop that adds c pairs of blocks to the pile of date Q: where the trail behind it begins, and its series.
   All series of stops (c = 0 to 4) are cases of these theorems. *)
(* where the trail begins, for any trail length t that the added pairs allow *)
Import lin3e221_full lin3e308_gate lin3e92_inv lin3e83_law lin3h94_tail.
Local Open Scope nat_scope.
(* a contact that does not pay for a merge leaves 2^p<=160*Y *)
Lemma stop_price ka i t : 3<=ka -> valOKh ka i (2+t) -> ~mergeOK ka i t -> (0<2^pK ka<=160*Yq ka i (2+t))%Z.
Proof.
 intros K V No. split;[apply Z.pow_pos_nonneg;unfold pK;lia|].
 apply Z.nlt_ge. intro Lt. exact (No (proj2 (merge_amount ka i t K V) Lt)).
Qed.
End lin3h96_stop.

Module lin3h94_lead.
Import lin3f79_train lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e130_ind lin3e707_train lin3e707_lead lin3e93_sweep
 lin3e707_start lin3h94_tail lin3f10_guard lin3f10_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e37_lean.
(* Any consecutive markers followed by the closing gap. *)
Lemma closing_train r k i n j u z h q b s :
 (1<=r)%Z -> 3<=k -> z<>KV -> 2<=j -> j+u<=n+2 ->
 expOK i (n+1) -> (capK k<=tokJ k i (n+1))%Z ->
 q+u+1<=ceiling k -> snugR r k z h q b s ->
 exists d, Train s (map (mark k i) (seq j u)++[L6K k]) d /\
           snugR r k z h (q+u+1) 2 d.
Proof.
 intros R0 K Z0 J B X T C F.
 pose proof (lin3e708_shape.markers_paid k i n j u K J B X T) as Paid.
 destruct (last_gap k K) as (D & R).
 pose proof (broad_train_r r k z h _ _ R0 K Z0 Paid D q b s) as Walk.
 rewrite length_map,length_seq,R in Walk. exact (Walk C F).
Qed.
Theorem lead_pass m :
 let k:=S m+2 in Nat.even m=true ->
 exists d, Train (sEA m) (front m) d /\ snugR lin3xs6_rel.entry k K1 0 (PK k+7) 2 d.
Proof.
 intros k E. destruct (init_margin m E) as [b B].
 set (i:=listEnd k-2).
 pose proof (last_mark m 1 ltac:(lia)) as Last. cbv zeta in Last. rewrite E in Last.
 destruct Last as (X & T). change (expOK i 4) in X. change (capK k<=tokJ k i 4)%Z in T.
 assert (A:3<=k) by (unfold k;lia).
 pose proof (proj1 (large_scale k A)) as Q.
 replace (PK k+7) with (PK k+4+2+1) by lia.
 exact (closing_train lin3xs6_rel.entry k i 3 3 2 K1 0 (PK k+4) b _ ltac:(discriminate) A
   ltac:(discriminate) ltac:(lia) ltac:(lia) X T
   ltac:(unfold PK,ceiling;rewrite Nat.pow_2_r;nia) B).
Qed.
End lin3h94_lead.

Module lin3i05_unit.
Import lin3e92_inv lin3e707_token lin3f10_guard lin3e35_kap lin3e83_law lin3e92_crossz lin3e134_tok lin3e477_index lin3e72_ind lin3e72_join
 lin3e140_dth lin3e140_gap lin3e196_num lin3e707_lead lin3e105_skel lin3e111_marg lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The last pair of a pinch costs between 4/15 and all of 2^pK. So it uses
   the token up, and the gap that it leaves is broad. *)
Theorem last_crossing m :
 let ka:=(S m+2)%nat in let i:=(listEnd ka-1)%nat in
 Nat.even m=false -> tokJ ka i 2<=14 /\ forall gz,3*Z.of_nat gz=14-tokJ ka i 2 -> broad ka (N.of_nat gz).
Proof.
 intros ka i Ew. assert (K:(3<=ka)%nat) by (unfold ka;lia). pose proof (last_exp ka K) as E. fold i in E.
 pose proof (final_scale ka K) as F. fold i in F.
 replace (Nat.even ka) with true in F by (unfold ka;rewrite lin3e78_old.even_level,Ew;reflexivity). cbv iota in F.
 assert (B:64<=lin3e83_law.uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:Yq ka i 2=2^expZ i 2*(1479*(87+30*lin3e83_law.uK ka))).
 { unfold Yq,cqK. rewrite p2_pow. change (1021^Z.of_nat (2-2)) with 1.
   change (4*Z.of_nat i-6-8*Z.of_nat (2-2)) with (expZ i 2). ring. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (T:tokJ ka i 2<=14) by (apply (full_Y ka K i 2 ltac:(lia));rewrite Y,F;lia).
 split;[exact T|]. intros gz G.
 replace (N.of_nat gz) with (Z.to_N ((14-tokJ ka i 2)/3)) by (rewrite <-G,Z.mul_comm,Z.div_mul by discriminate;lia).
 exact (proj1 (lin3e708_power.full_broad ka i 2 K ltac:(unfold expZ,expOK in *;lia) ltac:(rewrite Y,F;lia) T)).
Qed.
Local Open Scope nat_scope.
Lemma pinch_sizes m : let k:=S m+2 in sizeC m=PK k+3 /\ qS m=P0K k+2.
Proof.
 intro k. pose proof (seq_level m) as HL.
 pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HL) as E. fold k in E.
 unfold sizeC,qS,PK. lia.
Qed.
(* The register that restarts over the dead one lies in the middle third of its range. *)
Lemma restart_margin m I : (scale m^2<=3*I<=2*scale m^2)%Z -> let k:=S m+2 in
 snugR lin3xs6_rel.entry k K1 1 (PK k+3) (bres I) (K1,[0],sizeC m,I).
Proof.
 intros L k. destruct (pinch_sizes m) as (E & _). fold k in E.
 rewrite <-scale_square,E in L.
 replace (S (PK k+3)) with (S (S (S (S (PK k))))) in L by lia. rewrite <-p4_eq,!lin3e93_sweep.fourS in L.
 apply lin3xs6_rel.marginF_low;[discriminate|]. unfold lin3xs6_rel.entry. rewrite E. split.
 - unfold fits. repeat split. left. split;[apply bres_lt|reflexivity].
 - exists (64*p4 (PK k))%Z. replace (PK k+3) with (S (S (S (PK k)))) by lia. pose proof (lin3e93_sweep.four_pos (PK k)).
   unfold Mg,zl. rewrite !lin3e93_sweep.fourS. change (lin3xs6_rel.keep K1 (p4 (PK k))) with (32*p4 (PK k))%Z. lia.
Qed.
Lemma dead_broad m h : deadGap m (Z.of_nat h) -> broad (S m+2) (N.of_nat h) /\ rN (N.of_nat h)=1.
Proof.
 intros (L & U & M). destruct (pinch_sizes m) as (E & F). set (k:=S m+2) in *.
 pose proof (scale_q m) as Q. rewrite F in Q. replace (S (P0K k+2)) with (S (S (S (P0K k)))) in Q by lia. rewrite <-p4_eq,!lin3e93_sweep.fourS in Q.
 rewrite <-scale_square,E in U. replace (S (PK k+3)) with (S (S (S (S (PK k))))) in U by lia. rewrite <-p4_eq,!lin3e93_sweep.fourS in U.
 pose proof (lin3e93_sweep.four_pos (P0K k)). unfold broad,rN. split;lia.
Qed.
Lemma pair_cap m :
 let k:=S m+2 in let i:=listEnd k-3 in
 Nat.even m=false -> expOK i 5 /\ (capK k<=tokJ k i 5)%Z.
Proof.
 intros k i E. pose proof (last_mark m 2 ltac:(lia)) as T. cbv zeta in T. rewrite E in T.
 exact T.
Qed.
End lin3i05_unit.
