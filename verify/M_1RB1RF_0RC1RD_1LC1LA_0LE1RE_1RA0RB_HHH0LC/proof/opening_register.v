(* The first ascent of a level and the register that then stands in front of the rows. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require root_date_index train_step child_height child_of_merge level_death level_number list_read machine_rules merge_fee opening_root
 pair_first pair_placed pair_start register_end register_state root_free root_turn row_gaps size_level sweep_tape train_left visit_leave
 visit_loose_row pair_turn.
From L3 Require Import child_enter merge_token row_visit size_row token_balance visit_contact.
Import register_end pair_start turn_paid pair_placed child_of_merge size_level row_gaps row_visit merge_token child_enter machine_rules sweep_tape
 register_state list_read visit_contact level_death pair_place merge_fee level_number root_turn pair_first token_balance train_left.
Local Open Scope nat_scope.
(* The first ascent of a level. Behind the first gap lies the rear itself, so the register dies in that gap. The next one reads all that
   the two falls have left and dies there too. The three pairs that then close send an odd register to the train in front of the rear. *)
Theorem regular_ascent m R d gd : let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 (power q<=d)%Z -> (3*p4 (S (wide p))+d<=Z.of_nat gd)%Z ->
 exists h dst,(d-power q<=Z.of_nat h)%Z /\ h<=gd /\ DthAt m false gd R -[tm]->+ dst /\
 visit_leave.turnStop (S (upperP ka)) (ls (leftFrom ka 12 (Lres m)) (btoks (stripe ka 10 1))) (root_turn.behind false R true q h) dst.
Proof.
 intros ka p q Pow Room. assert (K:3<=ka) by (unfold ka;lia). assert (P:N.to_nat 487<=p) by (unfold p;pose proof (PZ ka);pose proof (lZ ka K);lia).
 assert (D:(0<=d)%Z) by exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ (four_pos _)) Pow).
 pose proof (compare_p4 (6+p) (wide p) ltac:(unfold wide;lia)) as C. rewrite p4plus in C. change (p4 6) with 4096%Z in C. pose proof (four_pos p) as Zp.
 pose proof (compare_p4 4 (p-3) ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. rewrite fourS in Room.
 destruct (parent_falls m false) as (s & B & (M & L) & (B4 & Bs) & Run). fold ka p in M,Bs,Run. pose proof (margin_small.BQ_ge (wide p)) as Bw.
 destruct (Run gd R (fun y T=>exists g,(4*p4 (wide p)<=Z.of_nat y<=16*p4 p+8*p4 (wide p) /\ Z.of_nat y mod 4=3 /\ d<=Z.of_nat g<=Z.of_nat gd)%Z /\ T=train Long (wide p) g R))
   as (y & T & h & s1 & B1 & c0 & (g & ((Y1 & Y2) & Y4 & Far & Max) & ->) & (Hb & H4) & Op & Start & Held).
 { intros l e Hold. destruct (train_step.register_dies 5 _ K1 _ _ s B _ gd R e ltac:(lia) Big M L ltac:(clear - Room D C Zp;lia) Hold) as (y & g & ((Y1 & Y2) & G1 & G2) & Res & Die).
   destruct (Res ltac:(lia)) as (Y4 & _). rewrite fourS in Y1. cbn [register_cells.tofs] in Y4. exists y,(train Long (wide p) g R).
   split;[exists g;split;[|reflexivity];clear - Y1 Y2 Y4 G1 G2 Bs B4 Bw Room D;lia|]. split;[rewrite fourS;clear - Y1 C Zp;lia|exact Die]. }
 clear Run. rewrite fourS in Hb. set (l:=leftFrom ka 4 (Lres m)).
 destruct (regular_fall ka h g s1 B1 l R c0 K ltac:(fold p;rewrite fourS;clear - Hb H4 Y1 Y2 Y4 C Zp;lia) (Z.le_trans _ _ _ Pow Far) Op Held) as (v & f & (Lo & Hi) & Gap & Back). fold p q in Lo,Hi,Gap,Back. clear D C Zp Big Bw Room M L B4 Bs Y1 Y2 Y4 Hb H4 Op Held Pow P.
 destruct (first_placement m 4 v ltac:(lia) (Z.le_trans _ _ _ (funds_next ka) Lo)) as (b & Bv & (_ & Lb) & First).
 destruct (root_date_index.early_cycle ka 4 0 b (leftFrom ka 12 (Lres m)) (train Short q f R) _ K ltac:(lia) ltac:(lia) (le_n _) (long_rear ka v b Lo Lb)) as ((Up0 & _) & Low & c & Up & Num).
 specialize (First (openTrain Short (q-1) f R)). rewrite (left_pair ka (4+2) _ K),(left_pair ka (4+2+2) _ K),(left_pair ka (4+2+2+2) _ K) in First by (apply list_read.early_fits;lia).
 exists f,c. split;[clear - Gap Far;lia|]. split;[clear - Gap Max;lia|]. split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Start Back) (progress_trans _ _ _ _ First Up))|].
 destruct (pair_place.early_index ka 10 1 K ltac:(unfold pair_turn.expOK;lia) ltac:(lia)) as (Ex & Wide).
 pose proof (proj2 (child_of_merge.narrow_test ka 4 1 K (le_n _) ltac:(unfold pair_turn.expOK;lia) Wide)) as Limit.
 apply (child_of_merge.paid_band ka 10 3 K Ex) in Wide. pose proof (merge_token.rem_nonneg ka 10 3 K ltac:(unfold pair_turn.expOK;lia)) as X0.
 pose proof (shrink_merge (PK ka) b _ (size_row.regA_PL ka 0 K) (merge_token.rem_nonneg ka 6 2 K ltac:(unfold pair_turn.expOK;lia))) as Sh.
 pose proof (child_cost.parentFee_nonneg (2*PK ka+3)) as U0. pose proof (available ka v Hi) as Most.
 assert (View:root_turn.behind false R true q f=train Short q f R) by (change (train Short (S (S (q-2))) f R=train Short q f R);f_equal;unfold q,next_size;lia). rewrite View.
 refine (visit_leave.child_stops (PK ka) (pair_turn.remT ka 10 3) (cycleGap ka 4 1) _ _ _ c (size_row.regA_PL ka 0 K) _ _ _ Num).
 - clear - Wide X0;lia.
 - set (w:=merge_fee.hitValue _ _ _). change (0<w)%Z in Up0. change (8*w<p4 (2*S (PK ka)+2))%Z in Limit. clear - Up0 Limit;lia.
 - replace (S (Pnx (PK ka))) with (S (sizeM ka+sizeM ka)) by (unfold sizeM,PEof,Pnx;lia). rewrite fourS,p4plus.
   pose proof (four_pos (sizeM ka)) as Sc. pose proof (Z.mul_pos_pos _ _ Sc Sc). pose proof (four_pos (S (S (sizeM ka)))).
   change (2+0) with 2 in *. change (4+2) with 6 in *. unfold thirdGap in *. lia.
Qed.
(* A level that starts in front of a word R. The gap pays for the way
   to the root and leaves the credit for every visit up to the height i. *)
Theorem first_register n i gd R src : let ka:=level n in firstHeight ka+3<=i ->
 visit_contact.room_after n gd (3*p4 i)%Z -> src=level_death.DthAt (S n) false gd R ->
 exists c,src -[tm]->+ c /\ root_free.registerAt false n (firstHeight ka) i gd R c.
Proof.
 intros ka Cap Room Begin. assert (K:4<=ka) by (change ka with (S (S n)+2);lia). set (d:=(3*p4 i)%Z) in *. set (p:=next_size (P0K ka)). set (z:=depthD ka).
 destruct (visit_contact.enough_depth ka i Cap) as (P1 & P2 & Budget). fold d p z in P1,P2,Budget.
 subst src. destruct (regular_ascent (S n) R d gd ltac:(change (power p<=d)%Z;lia) Room) as (h & dst0 & Far & BoundH & Run & Held).
 change (S (S n)+2) with ka in Far,Held. fold p in Far.
 fold p in Held. set (T0:=behind false R true p h) in *.
 assert (First:kept i gd (behind false R) true p T0).
 { exists h. split;[exact BoundH|]. split;[|reflexivity]. unfold root_turn.creditAt. fold d. lia. }
 assert (Eh:firstHeight ka=visit_loose_row.dbHeight (upperP ka) z) by (unfold firstHeight,visit_contact.throughD,visit_loose_row.dbHeight;rewrite <-token_balance.high_eq;reflexivity).
 destruct (proj1 (root_free.rear_turns false R i gd z ltac:(rewrite Eh in Cap;unfold visit_loose_row.dbHeight,pair_start.endHeight in Cap;lia)) (S (upperP ka)) p T0 (scalesD ka) (le_n _) First _ dst0 Held) as (T & v & ((Low & High) & Kept) & Move).
 change (sizeD (S (upperP ka)) (p-2)) with z in Low,High,Kept.
 assert (Z0:upperP ka+8<=z) by (unfold z,depthD,sizeD,child_height.z3,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia).
 assert (Space:visit_loose_row.spacing (upperP ka) z).
 { assert (Fits:z+5<=qHigh ka<=2*z) by (clear;unfold z,qHigh,depthD,sizeD,child_height.z3,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia).
   unfold visit_loose_row.spacing. rewrite <-token_balance.high_eq. clear - Fits Z0. unfold upperP,Pnx in Z0. lia. }
 pose proof (compare_p4 (S (upperP ka+5)) (z-2) ltac:(lia)) as Up. rewrite fourS in Up. pose proof (compare_p4 1 (upperP ka+5) ltac:(lia)) as Few. change (p4 1) with 4%Z in Few. pose proof (four_pos z).
 destruct (opening_root.late_opening false n v z i gd R T ltac:(fold ka;lia) Space Kept) as (dst & Next & Reg).
 rewrite Eh. exists dst. split;[|exact Reg]. exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Move) Next).
Qed.
