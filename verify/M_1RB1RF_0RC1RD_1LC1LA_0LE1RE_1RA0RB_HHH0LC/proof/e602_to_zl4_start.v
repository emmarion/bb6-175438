(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_d1_level2 e235_to_x75_room e306_to_e534_residue b2_to_s3_walk e22_to_e57_ev d0_to_e18_cycle d18_to_d26_hand
 e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk e197_to_e356_size e206_to_e618_low e210_to_e690_price e21_to_e196_balance
 e221_to_e308_gate e225_to_e226_exit e311_to_e525_entry e33_to_e509_amount e360_to_e496_extra e407_to_e490_ten lin3i26_late e53_to_e231_rear
 e540_to_e559_prefix e74_to_e96_ind e93_to_e191_boundary r_to_t_count e242_to_f44_endv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e607_stack.
(* The first ascent needs the saved gap and a bound on the mass. *)
Import lin3e203_ret lin3e359_end lin3e365_bound lin3e365_merge lin3e485_clock lin3e494_front lin3e490_ten lin3e134_tok lin3e480_prices lin3e491_mass
 lin3e407_stack lin3e35_kap lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e213_pair lin3e233_word lin3e246_phase lin3e365_middle
 lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e190_merge lin3e93_sweep lin3e451_pairs lin3e359_cross lin3e365_start lin3e96_ind.
Definition firstAscent m R d gd src :=
 let ka:=S m+2 in let q:=next_size (P0K ka) in let l:=leftFrom ka 12 (Lres m) in
 exists h s n G dst, (d-power q<=Z.of_nat h)%Z /\ h<=gd /\
 (Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=8*p4 (above ka))%Z /\
 src -[tm]->+ dst /\
 stoppedOdd (above ka) (suffix12 m R h) dst (ls l (btoks (stripe ka 10 1))) s n G.
Theorem regular_ascent m R d gd src :
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_window m R d gd src -> firstAscent m R d gd src.
Proof.
 intros Pow Start.
 destruct Start as (u & h & g & U & Hh & Far & Max & Run).
 set (ka:=S m+2) in *.
 assert (H:3<=ka) by (unfold ka;lia).
 set (p:=P0K ka) in *.
 set (l:=leftFrom ka 4 (Lres m)) in *.
 destruct (regular_fall ka 0 h u g H ltac:(lia) Hh U (Z.le_trans _ _ _ Pow Far) l R) as (v & f & (Lo & Hi) & Gap & Back). fold p in Gap.
 assert (Left:(d-power (next_size p)<=Z.of_nat f)%Z /\ f<=gd) by (clear - Gap Far Max;lia). clear Gap.
 assert (RunStart:src -[tm]->+ start4_at m R v f).
 { eapply progress_trans;[exact Run|]. rewrite (left_pair ka 2 _ H) by (apply lin3e78_old.early_fits;lia). exact Back. }
 destruct (saved_ascent m R v f H Lo)
   as ((Pos & Yfalls & Limit) & t & s1 & z1 & e & Room & Num & Up).
 fold ka in Lo,Hi,Left,Pos,Yfalls,Limit,Room,Num,Up.
 pose proof (available ka v Hi) as Uavail.
 assert (Amount:(Z.of_N (N.of_nat (afterChild ka t e))<=p4 (sizeM ka)*p4 (sizeM ka))%Z)
   by (rewrite nat_N_Z;exact (Z.le_trans _ _ _ Room Uavail)).
 exists f,s1,z1,(N.of_nat (afterChild ka t e)).
 eexists. split;[exact (proj1 Left)|]. split;[exact (proj2 Left)|]. split.
 - pose proof (proj2 (linear_price ka 10 3 H ltac:(clear;lia) ltac:(clear - H;lia) ltac:(unfold expZ;clear;lia))) as A0.
   refine (ascent_band ka 10 (reserve10 ka) s1 z1 e _ H A0 (Z.lt_le_incl _ _ Pos) Num _).
   rewrite <-lin3e93_sweep.p4plus in Amount. replace (above ka) with (S (sizeM ka+sizeM ka)) by (unfold sizeM,PEof,above,childWidth;lia).
   rewrite lin3e93_sweep.fourS. lia.
 - split.
   + exact (progress_trans _ _ _ _ RunStart Up).
   + pose proof (child_middle ka 10 3 (reserve10 ka) s1 z1 e (N.of_nat (afterChild ka t e)) H Num Yfalls Limit Amount) as Mid.
     split;[exact Mid|].
     pose proof (odd_register (above ka) s1 (N.of_nat (afterChild ka t e)) (ls (leftFrom ka 12 (Lres m)) (btoks (stripe ka 10 1)))
       (N.to_nat z1) (suffix12 m R f) ltac:(unfold above,childWidth;lia) (proj1 Num) Mid) as At.
     rewrite Nat2N.id in At |- *. exact At.
Qed.
End lin3e607_stack.

Module lin3e607_seed.
Import lin3e221_place lin3r_rules lin3e216_room lin3e221_loop lin3e366_join lin3e540_entry lin3e602_drive lin3e93_sweep lin3e203_ret lin3e359_end
 lin3e494_front lin3e209_supply lin3e366_ends lin3e366_train lin3e35_kap lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3r_round
 lin3e223_place lin3e370_initial lin3e224_cross lin3b2_rle lin3e626_kind lin3d25_train lin3d28_dd lin3e451_pairs lin3e96_ind.
(* A contact of size q opens the first stripe of the root and keeps its tail.
   Both forms of the exit put the same gap in front of the suffix. *)
Theorem contact_placed m q z src : let ka:=S m+2 in upperP ka+5<=z -> z+2<=q ->
 crosses q (ls (leftFrom ka 12 (Lres m)) (btoks (stripe ka 10 1))) src ->
 exists W R,(2*p4 z<=Z.of_nat W<=2048*p4 q+2)%Z /\ tailAt (fun p=>q<=p<=q+2) R /\
  src -[tm]->+ placed ka 12 2 (leftFrom ka 14 (Lres m)) W (den R 0inf).
Proof.
 intros ka Z0 Q (s & p & v & dst & Tl & (Low & High) & Run & Exit).
 assert (Y:(p4 (S z)<=Z.of_nat (v+2))%Z) by (pose proof (compare_p4 (S z) q ltac:(lia));lia).
 destruct (store_suffix (fun p=>q<=p<=q+2) s p Tl) as (T & ET & TA). rewrite ET in Exit.
 pose proof (four_pos z). rewrite fourS in Y.
 destruct (lin3i26_late.first_stripe false m (N.of_nat (v+2)) z (den T 0inf) Z0 ltac:(lia)) as (Size & Open).
 exists (lowerGap ka 12 1 (N.of_nat (v+2))),T. split;[|split;[exact TA|]].
 - change (2*p4 z<=Z.of_nat (lowerGap ka 12 1 (N.of_nat (v+2)))<=Z.of_N (N.of_nat (v+2)))%Z in Size. lia.
 - refine (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ (lin3e526_join.exit_ready _ _ _ _ Exit) _)).
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia. exact Open.
Qed.
(* A level that starts in front of a finite word R. The gap pays for the way
   to the root and leaves the credit for every visit up to the height i. *)
Theorem first_register n i gd R src : let ka:=level n in lin3e25_body.Fin R -> 4<=ka -> firstHeight ka+3<=i ->
 lin3e358_entry.room_after n gd (3*p4 i)%Z -> src=lin3e96_ind.DthAt (S n) false gd R ->
 exists c,src -[tm]->+ c /\ lin3h13_start.registerAt false n (firstHeight ka) i gd (trainRear R) c.
Proof.
 intros ka Finite K Cap Room Begin. set (d:=(3*p4 i)%Z) in *.
 destruct (lin3e473_tower.enough_depth ka i Cap) as (P1 & P2 & Budget). fold d in Budget.
 pose proof (lin3e607_stack.regular_ascent (S n) R d gd src ltac:(change (S (S n)+2) with ka;lia)
   (lin3e607_parent.initial_parent (S n) gd R d src ltac:(lia) Room Begin)) as (h & s & cn & G & dst0 & Far & BoundH & Bound & Run & M & Held).
 fold ka in Bound. assert (H:3<=ka) by lia. rewrite (shapeD (S n) R h) in Held.
 set (z:=depthD ka) in *.
 destruct (turn_death (above ka) (spanD ka) _ _ _ h R dst0 (scalesD ka) M Bound
   ltac:(change (power z<=Z.of_nat h)%Z;clear - Budget Far;pose proof (Z.pow_nonneg 4 (Z.of_nat (z+3)) ltac:(lia));unfold power,z,ka,level in *;lia) Held) as (y & f & ((Y & Yhi) & L & U) & Move).
 change (sizeD (above ka) (spanD ka)) with z in Y,Yhi,L,U.
 assert (FarF:(d-power (next_size (P0K ka))-power z<=Z.of_nat f)%Z) by (clear - L Far;unfold ka,level in *;lia).
 assert (MaxF:f<=gd) by (clear - U BoundH;lia).
 assert (Fits:z+5<=qHigh ka<=2*z) by (clear;unfold z,qHigh,depthD,sizeD,lin3e233_train.z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia).
 assert (Space:lin3e521_scale.spacing (upperP ka) z).
 { pose proof (wideD ka) as Z0. change (upperP ka+5<=z) in Z0. unfold lin3e521_scale.spacing. rewrite <-lin3e225_short.high_eq. clear - Fits Z0. unfold upperP,Pnx in Z0. lia. }
 assert (Eh:firstHeight ka=lin3e521_scale.dbHeight (upperP ka) z) by (unfold firstHeight,lin3e371_drain.throughD,lin3e521_scale.dbHeight;rewrite <-lin3e225_short.high_eq;reflexivity).
 rewrite Eh in Cap |- *.
 destruct (lin3i26_late.late_opening false n (N.of_nat y) z z i gd f (trainRear R) K (wideD ka) (proj1 Fits)
   ltac:(rewrite nat_N_Z;rewrite fourS in Y;pose proof (four_pos z);lia) (lin3h13_trains.train_contacts R Finite)
   Space Cap
   (lin3e25_body.Fin_train _ _ _ _ Finite) MaxF) as (dst & Next & Reg).
 { pose proof (lin3e532_budget.growth (next_size (P0K ka)) z ltac:(pose proof (depth_formula ka);unfold z;lia)) as Small.
   pose proof (Z.pow_nonneg 4 (Z.of_nat (next_size (P0K ka)+3)) ltac:(lia)) as Pos. unfold lin3e532_budget.creditAt,d,power in *. clear - FarF Small Pos. lia. }
 exists dst. split;[|exact Reg]. refine (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Move) (evstep_progress_trans _ _ _ _ _ Next)).
 replace (N.to_nat (N.of_nat y-2)) with (y-2) by lia.
 exact (lin3s3_ret.walk_return [2;y] _ (openTrain Wide (z-1) f R) ltac:(pose proof (lin3e216_room.compare_p4 1 (S z) ltac:(lia));change (p4 1) with 4%Z in *;repeat constructor;lia)).
Qed.
End lin3e607_seed.
