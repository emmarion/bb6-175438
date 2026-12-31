(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e74_to_e96_ind e21_to_e196_balance d18_to_d26_hand e136_to_e608_balance e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e33_to_e509_amount e360_to_e496_extra e37_to_e127_toti e39_to_w48_pow
 e494_to_h10_route e495_to_e498_short e53_to_e231_rear e83_to_e105_model e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi.
From L3 Require lin3e35_kap lin3e93_sweep lin3e9_inv lin3r_rules.
Unset Lia Cache. Unset Nia Cache.

Module lin3e548_count.
Import lin3e83_law lin3e224_margin lin3e221_next.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e203_ret.remains lin3e203_ret.exitCost lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap
 lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Import lin3h05_origin.
Lemma room_bound o m Q : let k:=S m+2 in
 (36*Z.of_nat Q+169+2*Z.of_nat k<=pK k)%Z -> roomAtO o m Q.
Proof. intro k. unfold roomAtO,indexO,countO,margin,smallIndex. fold k. destruct o;cbn [lin3e368_origin.origin];lia. Qed.
End lin3e548_count.

Module lin3e490_ten.
Import lin3r_rules lin3e35_kap lin3e494_cycle lin3e360_open lin3e485_clock lin3e220_choice lin3e494_front lin3e213_pair lin3e365_merge lin3e365_start
 lin3e483_join lin3e361_rear lin3e222_guard lin3e222_values lin3e222_child lin3e225_gap lin3e38_l1c lin3e359_end lin3e93_sweep lin3d25_train
 lin3d28_dd lin3e451_pairs lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem saved_ascent m R v h :
 let ka:=S m+2 in let w:=reserve10 ka in
 3<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 let y:=childTest ka 10 3 w in
 (0<signedM ka 10 3 w /\ 0<y /\ 4*y<=p4 (sizeM ka))%Z /\
 exists g s n e, (Z.of_nat (afterChild ka g e)<=Z.of_nat v)%Z /\ childNumbers ka 10 3 w s n e /\
 start4_at m R v h -[tm]->+ ascent ka (leftFrom ka 12 (Lres m)) (stripe ka 10 1) s n g e (suffix12 m R h).
Proof.
 intros ka w K V. assert (H:3<=ka) by lia.
 destruct (first_placement m 4 v ltac:(lia)
   (Z.le_trans _ _ _ (funds_next ka) V)) as (b & E & B & (_ & L) & First).
 pose proof (long_rear ka v b V L) as Q.
 destruct (early_cycle ka 4 0 b (leftFrom ka 12 (Lres m)) (suffix12 m R h) _ K ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) Q)
   as ((Pos & Up0 & _) & s & n & e & Data & _ & Run).
 split.
 { split;[exact Pos|]. split;[exact Up0|].
   pose proof (lin3e492_band.narrow_test ka 4 1 w H (le_n _) ltac:(unfold lin3e92_inv.expOK;lia)
     (proj2 (lin3e221_cross.early_merge ka 10 1 K ltac:(lia) ltac:(lia)))
     (lin3e222_pair.cycle_exact_at ka 4 0 H ltac:(unfold lin3e92_inv.expOK;lia))) as (_ & T).
   change (8*childTest ka 10 3 w<4^Z.of_nat (2*S (lin3e35_kap.PK ka)+2))%Z in T.
   rewrite (proj2 (width_eq ka)),p4_eq. lia. } exists (residueM ka 6 2 b),s,n,e. split.
 - pose proof (shrink_merge ka 6 2 b H
     (lin3e221_blocks.rem_nonneg ka 6 2 H ltac:(unfold lin3e92_inv.expOK;lia))).
   pose proof (ccU_K ka H). pose proof (LpN_lin (2*lin3e35_kap.PK ka+3)).
   unfold afterChild;lia.
 - split;[exact Data|]. specialize (First (openTrain Short (next_size (P0K ka)-1) h R)).
   rewrite (left_pair ka (4+2)),(left_pair ka (4+2+2)),(left_pair ka (4+2+2+2)) in First by (exact H || (apply lin3e78_old.early_fits;lia)).
   exact (progress_trans _ _ _ _ First Run).
Qed.
End lin3e490_ten.
