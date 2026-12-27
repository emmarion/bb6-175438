(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e197_to_e213_contact e229_to_e549_four
 e232_to_e493_land e246_to_i25_sizes e267_to_e581_range e27_to_e28_merge e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e39_to_w08_pow
 e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core e491_to_e706_join e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e549_to_i12_two
 e554_to_e698_cut e565_to_exv_law e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e589_to_e622_adj e630_to_e674_lift e645_to_x17_dig
 e83_to_e89_tokj e92_to_e509_factor m1_to_m2_reent.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e685_cost.
Import List lin3e27_geo lin3e40_w4 lin3e41_fin lin3e20_zone lin3e38_lvl lin3e39_inst lin3e566_weight lin3e586_orbit lin3e588_cost lin3e641_seed
 lin3e641_rate lin3e641_shift lin3e641_early lin3e644_floor.
Local Opaque lamT kapT childWeight lin3e566_law.thirdBase.
Definition priced k i a (b:account) :=
 sizeR b=PL k (S i) /\ scaleR b=lamT i /\ offsetR b=kapT k i /\
 (vL (lamT i) (kapT k i) (9*Z.of_nat (PL k (S i))+111)<=totalR b)%Z /\
 covers k i (totalR b) (bound_age a).
Lemma next_price k i a V : 6<=k ->
 covers k i V (bound_age (S a)) ->
 priced k (S i) a
  (accountOf (Pnx (PL k (S i))) (lamT (S i)) (kapT k (S i))
    (childWeight (PL k (S i)) (lamT i) V)).
Proof.
 intros K H. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (covers_regular k i V a H)].
 eapply Z.le_trans;[exact (any_floor k i V 5 ltac:(lia) (proj1 H) (or_intror eq_refl))|].
 exact (proj2 (first_two (lamT i) (PL k (S i)) V 5 (lamT_ge i) (proj1 H) (or_intror eq_refl))).
Qed.
Lemma all_prices k z a : 6<=k -> z+a+6=k ->
 priced k (z+3) a (accountAt k z).
Proof.
 intro K. revert a. induction z as [|z IH];intros a E.
 - exact (next_price k 2 a _ K (third_credit6 k a ltac:(lia))).
 - destruct (IH (S a) ltac:(lia)) as (P & L & C & _ & B).
   change (priced k (S (z+3)) a (advanceRow (accountAt k z))).
   unfold advanceRow. rewrite P,L,C,<-lamT_S,<-kapT_S. exact (next_price k (z+3) a _ K B).
Qed.
Theorem price_safe k z a h : 6<=k -> z+a+6=k ->
 h<=S (bound_age a) -> sectionCost (accountAt k z) h.
Proof.
 intros K E U. destruct (all_prices k z a K E) as (P & L & C & F & B).
 unfold sectionCost. rewrite P,L,C. split;[exact F|].
 exact (covered_price k (z+3) _ _ (h-1) ltac:(lia) B ltac:(lia)).
Qed.
End lin3e685_cost.

Module lin3e686_chain.
Import lin3e565_tail lin3e583_depth lin3e584_row lin3e584_plan lin3e585_origin lin3e588_cost lin3e598_fund lin3e599_bill lin3e616_small lin3e642_pay
 lin3e642_wide lin3e550_first lin3e597_cut.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Lemma first_ready k a : k=a+7 -> ready k 1.
Proof.
 intro E. assert (K:7<=k) by lia.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (fourth_paid k a E) as L.
 assert (U:1<=visits_left a) by (pose proof (left_enough a);lia).
 split;[exact (credit_one k 0 _ _ _ (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y)) L U)|].
 split;[|exact (link_next k 0 _ _ _ (start_link k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y) L U)].
 pose proof (digits_four k x y _ (PeanoNat.Nat.lt_le_incl _ _ K) X Y (le_n _)) as D.
 rewrite <-(initial_plan k y 0 0) in D.
 exact (next_cash (rowIndex 0) _ _ _ L U eq_refl D).
Qed.
Definition fundedPlan k y z :=
 rowAt k z (match z with 0=>thirdLength y | S _=>visits_left (k-6-z) end).
Lemma first_link k a y I :
 k=a+7 -> visits_left (S a)<=thirdLength y -> altitude k 1+3<=I ->
 routeLink I (fundedPlan k y 0) (fundedPlan k y 1).
Proof.
 intros K Y B. unfold fundedPlan. replace (k-6-1) with a by lia.
 destruct (fourth_paid k a K) as (X & V & H & R & P & M & D & F & G & _).
 split;[exact X|]. split;[exact V|]. split;[exact H|]. split;[exact R|].
 split;[exact P|]. split;[exact M|]. split;[exact D|]. split;[exact F|].
 split;[exact G|]. split;[rewrite last_age in Y;exact Y|exact B].
Qed.
End lin3e686_chain.

Module lin3e686_room.
Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e270_range lin3e521_scale lin3e579_speed lin3e581_range lin3e584_row lin3e584_plan lin3e585_origin
 lin3e592_limit lin3e598_path lin3e681_scale lin3e684_depth.
Local Opaque P0K altitude amount.
Lemma reserve_space k z : 6<=k -> z<=k ->
 spacing (dP (profile k z)) (altitude k z) /\
 altitude k z+6<=PEof (dP (profile k z)).
Proof.
 intros K Z0. assert (A:k+3<=P0K k).
 { pose proof (lin3e92_crossz.lK_lin k ltac:(lia)). change (k+3<=N.to_nat (23*lin3e35_kap.lK k+4)). lia. }
 assert (R:forall i,i<=k -> altitude k i+6<=PEof (dP (profile k i))).
 { intros i J. rewrite price_at. unfold PEof. pose proof (altitude_line k i). lia. }
 split;[|exact (R z Z0)].
 induction z as [|z IH];[exact (entry_spacing k K)|].
 rewrite (proj1 (profile_next k z)).
 exact (proj2 (proj2 (spacing_step _ _ (IH ltac:(lia)))) (R z ltac:(lia))).
Qed.
Lemma small_speed k z : 1<=z<=k -> k<60 ->
 S (dh (profile k z))<=speed (rowIndex z)*3 /\
 S (childH k (rowIndex z))<=digits (rowIndex z).
Proof.
 intros Z0 K. change (S (span k (rowIndex z))<=speed (rowIndex z)*3 /\ S (childH k (rowIndex z))<=digits (rowIndex z)).
 unfold digits,childH,span.
 destruct z as [|z];[lia|]. change (rowIndex (S z)) with (S (rowIndex z)).
 pose proof (speed_room z). pose proof (speed_room (S z)).
 unfold rowIndex in *. lia.
Qed.
End lin3e686_room.

Module lin3e686_pay.
Import lin3e41_tow lin3e270_range lin3e570_row lin3e573_land lin3e579_class lin3e581_range lin3e582_route lin3e584_row lin3e584_plan lin3e585_hit
 lin3e588_cost lin3e616_small lin3e642_pay lin3e642_fund lin3e645_wide lin3e685_cost lin3e630_seed lin3e42_fast lin3e579_tower lin3e686_room.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Lemma positive_row k z : 6<=k -> 1<=z<=k ->
 LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K Z0. destruct (Nat.eq_dec z 1) as [->|D];[|apply all_profiles;lia].
 split;[exact (young_ok k K)|]. split;[exact (regA_PL k 5 ltac:(lia))|].
 unfold profile. apply generated_class;[lia|].
 pose proof (proj1 (young_width k K)) as U. unfold childH in U. lia.
Qed.
Lemma paid_small k z a :
 let d:=profile k z in let r:=amount k z in
 6<=k<60 -> 1<=z -> z+a+6=k -> ready k z ->
 forall u,u+4<=visits_left a -> fourFund d r u.
Proof.
 intros d r [K H] L E (C & A & B).
 destruct (positive_row k z K ltac:(lia)) as (D & R & Q).
 destruct (small_speed k z ltac:(lia) H) as [T J].
 pose proof (use_full k z _ D R eq_refl Q C T B
   (price_safe k z a (visits_left a) K E (le_n _))) as F.
 intros u U. split;[intros h G;apply F;lia|].
 assert (W:forall h,S u<=h<=u+3 -> rowFund d r h) by (intros h G;apply F;lia).
 pose proof (row_hit d r u R (proj1 C) W) as P.
 apply (accepted_route _ _ _ P).
 set (i:=rowIndex z) in *. exists (childH k i),(childH k i),0.
 destruct (all_width k z K ltac:(lia)) as [X Y].
 exact (precise_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
   X Y D (W (S u) ltac:(lia)) (W (S (S u)) ltac:(lia)) (proj1 P) A (Nat.le_trans _ _ _ J (Nat.le_add_l _ _))).
Qed.
End lin3e686_pay.

Module lin3e687_link.
Import lin3e565_seed lin3e565_tail lin3e566_core lin3e573_land lin3e583_depth lin3e583_block lin3e584_row lin3e584_plan lin3e588_cost lin3e588_step
 lin3e642_pay lin3e685_cost lin3e686_room lin3e550_first lin3e597_cut lin3e686_pay lin3e568_lead lin3e588_part lin3e589_count lin3e591_child
 lin3e593_free lin3e686_chain.
Local Opaque lin3e35_kap.P0K altitude amount visits_left Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat
 Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma full_link k z a I :
 6<=k -> 1<=z -> z+a+6=k -> ready k z ->
 altitude k (S z)+3<=I ->
 routeLink I (rowAt k z (visits_left a)) (rowAt k (S z) (thirdLength (visits_left a))).
Proof.
 intros K L E C B. pose proof (left_enough a) as N.
 destruct (le_dec 60 k) as [H|H].
 - destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
   pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x H X);lia)) as R.
   assert (A:billFor k I z (visits_left a)).
   { split;[lia|]. split;[exact B|]. exact (price_safe k z a _ K E (le_n _)). }
   pose proof (independent_tests k (Nat.iter z thirdDate (visits_left a)) z) as T.
   rewrite lift_count in T.
   apply (covered_link k I z (visits_left a) H ltac:(lia) C A).
   apply part_blocks;[lia|]. exact (cert_part k x y I z _ H X R C A (T ltac:(lia))).
 - pose proof (paid_small k z a ltac:(lia) L E C) as F.
   destruct (reserve_space k z K ltac:(lia)) as [P M].
   pose proof (proj1 (proj2 (positive_row k z K ltac:(lia)))) as R.
   pose proof (F 1 ltac:(lia)) as [Y U].
   pose proof (proj1 (third_tail (visits_left a) ltac:(lia))) as G.
   split;[exact (profile_next k z)|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact R|]. split;[exact P|]. split;[exact M|].
   split;[exact (proj1 (F 0 ltac:(lia)) 0 ltac:(lia))|].
   split.
   + split;[intros h A;apply Y;lia|]. split;[exact U|].
     exact (proj2 (row_hit _ _ 1 R (proj1 (proj1 C)) (fun h A=>Y h ltac:(lia)))).
   + split.
     * change (forall l,l<=thirdLength (visits_left a) -> routePaid (profile k z) (amount k z) l).
       intros l W. apply (F (localDate l)). unfold thirdDate in G. unfold localDate. lia.
     * exact (conj G B).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma ready_all k z a : 6<=k -> 1<=z -> z+a+6=k -> ready k z.
Proof.
 intros K L. revert a. induction L as [|z L IH];intros a E.
 - apply (first_ready k a);lia.
 - pose proof (IH (S a) ltac:(lia)) as R.
   pose proof (full_link k z (S a) _ K L ltac:(lia) R (le_n _)) as B.
   rewrite shrink_left in B.
   exact (advance_ready k _ z _ _ R B ltac:(pose proof (left_enough a);lia)).
Qed.
End lin3e687_link.
