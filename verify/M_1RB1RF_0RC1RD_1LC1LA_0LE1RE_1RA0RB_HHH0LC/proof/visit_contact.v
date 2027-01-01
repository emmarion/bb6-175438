(* A contact of a level's rows: the loose row, the return and the amounts, and when the merge before it was paid. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height child_of_merge level_death list_read machine_rules margin_range margin_small pair_first pair_placed pair_start
 reading_table register_end register_head register_jump register_state size_costs size_level tape_walk token_formula walk_left_end pair_turn
 pinch_register row_price_level.
From L3 Require Import pair_start child_enter counter_level counter_pass frozen_word margin_law merge_token row_visit size_regular size_row
 token_balance.
Import ListNotations.

Module visit_contact.
Import child_height frozen_word size_level pair_first merge_token row_visit pair_start register_state level_death child_enter child_of_merge
 pair_place token_balance size_row price_charge contact_child_words machine_rules tape_walk List margin_range margin_law reading_table register_end.
Local Open Scope Z_scope.
Definition separation (q p:nat) := (20<=p /\ p+6<=q /\ q+4<=3*p)%nat.
Local Open Scope nat_scope.
Definition sizeD q p := 3+z3 q p.
Lemma long_rear ka v b :
 (p4 (S (pair_start.next_size (P0K ka)))<=Z.of_nat v)%Z ->
 (Z.of_nat v<=Z.of_N b+64*p4 (PK ka))%Z ->
 (2*p4 (S (S (sizeM ka)))<=Z.of_N b)%Z.
Proof.
 intros V B.
 pose proof (compare_p4 (S (S (S (sizeM ka)))) (S (pair_start.next_size (P0K ka)))
   ltac:(unfold sizeM,PEof,PK,pair_start.next_size,end_size,tsize;lia)) as M.
 pose proof (compare_p4 (S (PK ka)) (sizeM ka) ltac:(unfold sizeM,PEof,PK;lia)) as L. rewrite fourS in L.
 rewrite !fourS in M. rewrite fourS in V. rewrite !fourS. lia.
Qed.
Definition spanD ka:= pair_start.next_size (P0K ka)-2.
Definition depthD ka:=sizeD (S (upperP ka)) (spanD ka).
Lemma scalesD ka : scales3 (S (upperP ka)) (spanD ka).
Proof. unfold scales3,upperP,row_visit.Pnx,childWidth,PK,spanD,pair_start.next_size,end_size,tsize,P0K. lia. Qed.
Lemma depth_formula ka : 5*depthD ka=13*pair_start.next_size (P0K ka)+20.
Proof. unfold depthD,sizeD,z3,upperP,row_visit.Pnx,childWidth,spanD,pair_start.next_size,end_size,tsize,PK. lia. Qed.
Definition throughD ka z := endHeight (qHigh ka) z.
Local Open Scope Z_scope.
(* What a merge or a child leaves of its gap is no more than the gap. *)
Lemma shrink_merge P g x : RegA P -> 0<=x -> (row_ascent.wordGap P g x<=g)%N.
Proof.
 intros H X. pose proof (merge_floor P H x X) as F. pose proof (four_pos (PEof P)).
 unfold row_ascent.wordGap,row_ascent.MRof. pose proof (visit_landing.Tthr_range (PEof P)). lia.
Qed.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 rowPrice m + 3*p4 (S (wide p)).
Definition room_after m gd d :=
 3*p4 (S (pair_first.wide (P0K (S (S m)+2))))+d<=Z.of_nat gd.
(* Every returning suffix begins with the same six-cell marker.
   The extra credit is unchanged by the common stop. *)
Theorem paid_death m a tail d :
 (exists X,tail=mk6 *> X) ->
 0<=d -> credit m+d<=Z.of_N a ->
 exists gd,walk_left_end.Barr0
   (counter_word.retS (level_death.pinchK m) ([S0]^^(N.to_nat a) *> tail)) -[tm]->+
   DthAt (S m) false gd tail /\
   Z.of_nat gd<=Z.of_N a /\ room_after m gd d.
Proof.
 intros (X & ->) D A.
 assert (J:rowPrice m<=Z.of_N a).
 { unfold credit in A. pose proof (four_pos (S (pair_first.wide (P0K (S (S m)+2))))). lia. }
 destruct (pinch_death m a 0 X J) as (gd & E & R).
 pose proof (turn_pos m) as C. destruct (start_pos (S m)) as (V0 & U0).
 exists gd. split;[exact R|]. split;[clear -E C V0 U0;unfold rowPrice,startPrice in E;cbv zeta in E;lia|]. unfold room_after,credit in *. lia.
Qed.

(* A register that has not crossed anything yet has a wide margin. *)
Lemma middle_margin q p I : (p+6<=q)%nat -> middle q I -> margin 5 (p4 (S p)) K1 1 q (bres I) (firstOdd q I).
Proof.
 intros A [L U].
 pose proof (compare_p4 (6+p) q ltac:(lia)) as C. rewrite p4plus in C. change (p4 6) with 4096 in C. pose proof (four_pos p).
 apply (margin_rate.born 5 _ K1 [0%nat] q I (p4 q/2));[lia|split;lia|]. unfold zl,margin_rate.keep. cbn [isV]. rewrite !fourS. lia.
Qed.
Lemma loose_margin q p D : (9<=p)%nat -> (p+4<=q)%nat -> p4 q<=2*D<3*p4 q -> margin 5 (p4 p) KE 0 q (bres D) (KE,[],q,D).
Proof.
 intros P A B.
 pose proof (compare_p4 (4+p) q ltac:(lia)) as C. rewrite p4plus in C. change (p4 4) with 256 in C. pose proof (four_pos p).
 pose proof (row_constants.p4_lin q ltac:(lia)) as L.
 apply (margin_rate.born 5 _ KE [] q D (p4 q/3));[lia|left;lia|]. unfold zl,margin_rate.keep. cbn [isV]. lia.
Qed.
Local Open Scope nat_scope.
Lemma tower_formula ka : 5*throughD ka (depthD ka)=29*pair_start.next_size (P0K ka)+45.
Proof.
 pose proof (depth_formula ka). unfold throughD,endHeight,qHigh,upperP,Pnx,PK,pair_start.next_size,end_size,tsize in *. lia.
Qed.
Local Opaque power P0K PK depthD.
(* A gap that pays for a visit at the height m pays for the first train and twice for the second. *)
Lemma enough_depth ka m : throughD ka (depthD ka)+3<=m ->
 (0<=power (pair_start.next_size (P0K ka)) /\ 0<=power (depthD ka) /\ power (pair_start.next_size (P0K ka))+2*power (depthD ka)<=3*p4 m)%Z.
Proof.
 intro H. pose proof (tower_formula ka). pose proof (depth_formula ka).
 Local Transparent power. unfold power.
 pose proof (compare_p4 (pair_start.next_size (P0K ka)+3) m ltac:(lia)). pose proof (four_pos (pair_start.next_size (P0K ka)+3)).
 pose proof (compare_p4 (depthD ka+3) m ltac:(lia)). pose proof (four_pos (depthD ka+3)). lia.
Qed.
(* The height of the register that the first contact of a level leaves. *)
Definition firstHeight ka := throughD ka (depthD ka).
End visit_contact.

Module turn_paid.
Import row_visit size_level pair_start pair_first merge_token token_formula register_head register_state margin_law level_death counter_level
 machine_rules pair_placed frozen_word tape_walk list_read.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* Back on a blank tail, the carried digit pays a full unit whenever
   the head slot exists, even if that digit was zero. *)
Lemma paid_exit r X k h q b s :
 (1<=r)%Z -> (0<=X)%Z -> 21<=q ->
 margin r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\
  (8*Z.of_nat q+4<=I+Z.of_nat h*p4 (S q))%Z /\
  (4*p4 (q-16)+4*Z.of_nat q+6 <=
   I+Z.of_nat h*p4 (S q) <= 2*p4 (S q))%Z.
Proof.
 intros R A Q F.
 destruct (margin_rate.margin_window r X k h q b s R A F) as (Hd & I & -> & L & H & W & M).
 (* half of the distance pays four times the price at size q-16, the other half the linear cost of the end *)
 pose proof (margin_small.BQ_small q Q). pose proof (margin_small.BQ_ge q).
 assert (p4 q=4294967296*p4 (q-16))%Z by (replace q with (16+(q-16)) at 1 by lia;apply register_size.p4plus).
 unfold margin_rate.keep in M. assert (32*X+4*p4 (q-16)+24*Z.of_nat q+28<=I+hv Hd*p4 (S q))%Z by (destruct (isV k);lia).
 pose proof (register_size.fourS q).
 exists Hd,I. split;[reflexivity|]. split;[exact L|].
 assert (P:(0<=p4 (q-16))%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 subst h. destruct (hok_cases _ H) as [->|[->| ->]];cbn [hv length] in *;lia.
Qed.
Local Open Scope Z_scope.
Lemma available ka v :
 let q:=pair_start.next_size (P0K ka) in let z:=sizeM ka in
 Z.of_nat v<=3*p4 (S q) -> Z.of_nat v<=p4 z*p4 z.
Proof.
 intros q z V. rewrite <-p4plus.
 pose proof (compare_p4 (S (S q)) (z+z)
  ltac:(unfold q,z,sizeM,PEof,PK,pair_start.next_size,end_size,tsize;lia)) as T.
 rewrite fourS in T. pose proof (four_pos (S q)). lia.
Qed.
Local Open Scope nat_scope.
(* Closing the first pair leaves an ordinary placement, with an
   empty stripe and the entire rear still available. *)
Theorem first_placement m i v :
 let ka:=S m+2 in
 i<=12*ka -> (256*p4 (PK ka)<=Z.of_nat v)%Z ->
 exists b, (b<=N.of_nat v)%N /\
 (64*p4 (PK ka)<=Z.of_N b /\ Z.of_nat v<=Z.of_N b+64*p4 (PK ka))%Z /\
 forall r, row_visit.ready (leftFrom ka i (Lres m)) ([S0]^^(v-2) *> mk6 *> r) -[tm]->+
 placed ka i 0 (leftFrom ka (i+2) (Lres m)) b (mk6 *> r).
Proof.
 intros ka J V. assert (H:3<=ka) by (unfold ka;lia).
 destruct (pair_fee ka i H J) as (Size & _ & Low & _). set (F:=pairFee ka i) in *.
 pose proof (Lp_Z (PK ka)) as L. pose proof (compare_p4 (S (P0K ka)) (PK ka) ltac:(unfold PK;lia)) as M.
 pose proof (row_constants.p4_lin (PK ka) ltac:(pose proof (size_costs.P0_ge ka H);unfold PK;lia)) as Lin. rewrite fourS in L.
 pose proof (price_register.toll_nonneg (PK ka)) as Toll. assert (Top:(price_register.tollL (PK ka)<=8*Z.of_nat (register_round.Lp (PK ka)))%Z) by (unfold price_register.tollL,price_register.AP;rewrite register_jump.LpN_eq;lia).
 set (d:=(Z.of_nat v-2-room_at ka i-F-price_register.tollL (PK ka))%Z). set (b:=Z.to_nat d).
 exists (N.of_nat b). split;[unfold b,d;lia|]. split;[unfold b,d;lia|].
 intros r. rewrite (left_pair ka i _ H) by (apply list_read.early_fits;lia). set (l:=leftFrom ka (i+2) (Lres m)).
 destruct (proj2 (pair_turn.pair_turn ka H i (list_read.early_fits ka (S i) H ltac:(lia))) (Z.of_nat v) (price_register.tollL (PK ka)+Z.of_nat b)%Z l (mk6 *> r) ltac:(unfold b,d;lia) ltac:(lia)) as (c & Go & C).
 replace (Z.to_nat (Z.of_nat v-2)) with (v-2) in Go by lia. refine (progress_trans _ _ _ _ Go _).
 pose proof (toll_walk (PK ka) (price_register.tollL (PK ka)+Z.of_nat b) _ _ _ _ ltac:(unfold PK;lia) ltac:(lia) C) as Place.
 replace (Z.to_N (price_register.tollL (PK ka)+Z.of_nat b-price_register.tollL (PK ka))) with (N.of_nat b) in Place by lia. exact Place.
Qed.
End turn_paid.
