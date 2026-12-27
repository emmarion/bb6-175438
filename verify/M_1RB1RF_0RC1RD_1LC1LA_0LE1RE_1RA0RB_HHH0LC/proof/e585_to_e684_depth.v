(* 28 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e264_to_e297_weight
 e267_to_e581_range e26_to_e485_digits e290_to_e549_weight e292_account_to_send e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e39_to_w08_pow
 e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core e491_to_e706_join e503_to_e538_tests e516_credit_to_credit e516_to_e715_compare
 e522_to_e566_weight e522_to_e567_amount e537_to_e575_mod e547_to_h17_limit e549_to_i12_two e565_to_exv_law e573_to_e579_late e580_to_e581_gate
 e92_to_e509_factor.
From L3 Require lin3e596_link.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e585_origin.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e577_embed lin3e565_seed lin3e565_tail lin3e579_speed lin3e41_fin lin3e566_law
 lin3e572_real lin3e572_depth lin3e579_capital lin3e583_link lin3e583_depth lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first lin3e576_lower
 lin3e576_reset lin3e584_cash lin3e516_order lin3e555_class lin3e437_six lin3e554_source lin3e585_odd.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition digits i := 3*speed (S i)-7.
Definition exactCash i f := odd_at (digits i) (15*cash f).
Lemma next_digits i : digits (S i)=speed (S i)*3+digits i.
Proof.
 unfold digits,speed. rewrite (Nat.pow_succ_r 2 (S i)) by lia.
 pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia)). lia.
Qed.
Lemma next_cash i x y I :
 routeLink I x y -> 1<=limit y -> dlam (desc x)=lamT (S i) ->
 exactCash i x -> exactCash (S i) y.
Proof.
 intros L U E A. unfold exactCash. rewrite (route_cash _ _ _ L U),next_digits,E.
 exact (transfer_digit _ _ _ _ A).
Qed.
Lemma second_digits k x :
 60<=k -> exactCash 0 (secondData k x).
Proof.
 intro K. unfold exactCash,cash,capital.
 change (odd_at 41 (15*vL (dlam (secondD k)) (dkap (secondD k)) (initialUpper k))).
 rewrite scale3_here,offset3_here. exact (lin3e596_digit.initial_digit k 0 ltac:(lia)).
Qed.
Lemma fourth_digits k x y I :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 exactCash 2 (fourthData k y).
Proof.
 intros K X Y C.
 pose proof (next_spare k K).
 pose proof (lin3e596_link.regular_link k x I ltac:(lia) X ltac:(lia)) as L.
 pose proof (lin3e597_link.regular_third_link k x y I ltac:(lia) X (lin3e597_cut.below_length _ _ _ Y) C) as T.
 assert (B:1<=thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 assert (U:1<=thirdLength y).
 { pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B0. unfold thirdDate in B0. lia. }
 refine (next_cash 1 _ _ _ (prior_link _ _ _ T) U eq_refl _).
 refine (next_cash 0 _ _ _ (prior_link _ _ _ (include_link _ _ _ L)) B _ (second_digits k x K)).
 change (dlam (secondD k)=lamT 1). rewrite scale3_here. exact lam3_T.
Qed.
End lin3e585_origin.

Module lin3e585_unit.
Import lin3e9_inv lin3e110_c0 lin3e39_inst lin3e516_order lin3e516_digit lin3e579_speed lin3e585_odd lin3e93_sweep.
Local Open Scope Z_scope.
Lemma width15 h x n : odd_at n (15*x) ->
 (x mod mZ h=0 <-> (S h<=n)%nat).
Proof.
 intro V. rewrite <-(odd_width _ _ (S h) V),p4_eq.
 rewrite <-Z.mod_divide by (apply Z.pow_nonzero;lia).
 split.
 - intro A. change ((15*x) mod mZ h=0).
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos h);lia). reflexivity.
 - exact (odd_cancel 15 x (S h) eq_refl).
Qed.
Lemma scaled_width h x i n t : odd_at n (15*x) ->
 ((lamT i^Z.of_nat t*x) mod mZ h=0 <-> (S h<=speed i*t+n)%nat).
Proof.
 intro V. apply width15. rewrite (Z.mul_comm (lamT i^_)),Z.mul_assoc,Z.mul_comm.
 exact (odd_times _ _ _ _ (power_digit i t) V).
Qed.
End lin3e585_unit.

Module lin3e585_age.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e555_order lin3e573_order lin3e570_row lin3e579_age lin3e579_speed lin3e579_tower
 lin3e267_class lin3e579_sync lin3e270_range lin3e267_law lin3e35_kap lin3e581_range lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan
 lin3e516_order lin3e585_unit lin3e585_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition startDigits k z :=
 odd_at (digits (rowIndex z)) (15*capital (profile k z) (amount k z)).
Lemma at_entry k y D q z :
 exactCash (rowIndex z) (planned k y D q z) -> startDigits k z.
Proof.
 unfold exactCash,cash. cbv beta iota zeta delta [desc base planned]. exact (fun H=>H).
Qed.
Theorem scan_date k z u :
 60<=k -> z<=k -> startDigits k z ->
 let i:=rowIndex z in
 (alignedScan (profile k z) (amount k z) u <->
    k+2*i+15<=speed (S i)*(u-u/2+3)).
Proof.
 intros K H V i.
 destruct (profile_width k z K H) as (B & _).
 assert (J:2*S (span k i)<=PbK k) by (unfold childH in B;unfold i;lia).
 rewrite (youngest _ _ _ (proj1 (profile_ok k z K H))
   (generated_class k i (rowClass z) (span k i) 0 0 0 ltac:(lia) J)).
 unfold enoughAge. change (((lamT (S i)^Z.of_nat (u-u/2)*capital (profile k z) (amount k z))
    mod mZ (span k i)=0)%Z <-> k+2*i+15<=speed (S i)*(u-u/2+3)).
 rewrite (scaled_width _ _ _ _ _ V). fold i. unfold span,digits.
 rewrite (Nat.mul_add_distr_l (speed (S i)) (u-u/2) 3). assert (8<=speed (S i)) by
   (unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia).
 lia.
Qed.
Lemma paid_residue k i cl h a b w r v j :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S j<=PbK k -> LvD d ->
 odd_at (digits i) (15*capital d r) ->
 S j<=speed (S i)*(v-v/2)+digits i ->
 (rowPrice d r v mod mZ j=residue k j i)%Z.
Proof.
 intros d K J D V A. unfold residue. apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K J).
 - change ((capital d (valueAt d r v (v/2))) mod mZ j=0)%Z.
   rewrite mass_mark by (exact D || (pose proof (Nat.Div0.mul_div_le v 2);lia)).
   unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (proj2 (scaled_width j _ (S i) _ (v-v/2) V) A) as B.
   change ((dlam d^Z.of_nat (v-v/2)*capital d r) mod mZ j=0)%Z in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
End lin3e585_age.

Module lin3e585_hit.
Import lin3e9_inv lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e570_slots lin3e570_block lin3e579_speed lin3e267_class lin3e271_full
 lin3e38_lvl lin3e272_residue lin3e267_law lin3e35_kap lin3e581_range lin3e516_order lin3e585_origin lin3e581_gate lin3e580_sound lin3e585_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem precise_hit k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> 2*S j<=PbK k -> j<=PL k 2 -> LvD d ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 (0<=hitAt d r u)%Z ->
 odd_at (digits i) (15*capital d r) -> S j<=speed (S i)*(S u-S u/2)+digits i ->
 allGate (2*S (dP d)+2) j j 0 (Z.to_N (hitAt d r u) mod 4^N.of_nat (S j))=true.
Proof.
 intros d j K I0 H J D F G X V0 A.
 assert (L:forall v,S u<=v -> (rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v V. apply (paid_residue k i cl h a b w r v j ltac:(lia) H D V0).
     eapply Nat.le_trans;[exact A|]. apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
     pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le v 2). lia. }
 assert (E:(hitAt d r u mod mZ j=bill k i mod mZ j)%Z).
 { unfold hitAt,feeAt.
   rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L _ (le_n _)) (L (S (S u)) ltac:(lia))). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-Y. exact (bill_gate k i K I0).
Qed.
End lin3e585_hit.

Module lin3e585_marks.
Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e570_row lin3e573_scan lin3e15_ucls lin3e503_direct lin3e579_late
 lin3e579_speed lin3e579_tower lin3e270_range lin3e35_kap lin3e581_range lin3e584_row lin3e584_plan lin3e585_unit lin3e585_origin lin3e585_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition readyDigits k i t := k+2*i+15<=speed (S i)*(t+3).
Theorem mark_date k z u l :
 let i:=rowIndex z in let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> l<=u ->
 ((valueAt d r u l mod mZ (dh d)=dc d)%Z <-> readyDigits k i (u-l)).
Proof.
 intros i d r K H V L.
 destruct (profile_width k z K H) as (B & _).
 assert (J:2*S (span k i)<=PbK k) by (unfold childH in B;unfold i;lia).
 rewrite (age_iff d r u l (proj1 (profile_ok k z K H))
   (generated_class k i (rowClass z) (span k i) 0 0 0 ltac:(lia) J) L).
 change (((lamT (S i)^Z.of_nat (u-l)*capital d r) mod mZ (span k i)=0)%Z <-> readyDigits k i (u-l)).
 unfold startDigits in V. fold d r in V. rewrite (scaled_width _ _ _ _ _ V). fold i. unfold readyDigits,span,digits.
 rewrite (Nat.mul_add_distr_l (speed (S i)) (u-l) 3).
 assert (8<=speed (S i)) by (unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia).
 lia.
Qed.
Definition leftTests k z u :=
 let i:=rowIndex z in let d:=profile k z in let r:=amount k z in
 (forall l,l<=u/2 -> ~readyDigits k i (u-l) ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u l))) /\
 (~readyDigits k i (u-u/2) -> merge_test (dP d) (dD0 d) (rowPrice d r u)).
Lemma left_iff k z m u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> (0<=capital d r)%Z ->
 priceRange d r m -> u<=maxAge m ->
 (individualTests d r u <-> leftTests k z u).
Proof.
 intros d r K H V B P U.
 destruct (profile_ok k z K H) as [D R].
 split;[intros [A F];exact (conj (fun l L _=>A l L) (fun _=>F))|].
 intros [A F]. split.
 - intros l L. destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-l+3))) as [J|J].
   + pose proof (valid_mark d r m u l D B P U L) as W.
     pose proof (proj1 (proj2 (proj2 (proj2 (proj2 D))))) as Land.
     exact (Land _ (proj2 (mark_date k z u l K H V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) J) W).
   + exact (A l L J).
 - destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-u/2+3))) as [J|J].
   + exact (proj2 (aligned_tests d r m u D eq_refl R B P U (proj2 (scan_date k z u K H V) J))).
   + exact (F J).
Qed.
End lin3e585_marks.

Module lin3e585_guard.
Import lin3e41_tow lin3e573_order lin3e570_row lin3e573_scan lin3e573_land lin3e579_speed lin3e270_range lin3e581_range lin3e584_row lin3e584_plan
 lin3e584_test lin3e585_origin lin3e581_paid lin3e585_age lin3e585_hit lin3e585_marks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition feeReady k i l := k+2*i+16<=speed (S i)*(1+2*l+3).
Definition beforeAlignment k z m :=
 let d:=profile k z in let r:=amount k z in
 (forall u,u<=maxAge m -> leftTests k z u) /\
 (forall l,l<=S m -> ~feeReady k (rowIndex z) l ->
    lin3e581_paid.accepts (dP d) (hitAt d r (1+4*l))).
Definition remaining k z m :=
 priceRange (profile k z) (amount k z) m /\ beforeAlignment k z m.
Theorem remaining_iff k z m :
 60<=k -> z<=k -> initialCredit k z -> startDigits k z ->
 (needTests k z m <-> remaining k z m).
Proof.
 intros K H C A. rewrite <-(tests_exact _ _ _ K H C).
 destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U0 & _).
 pose proof (proj1 C) as B.
 set (i:=rowIndex z) in *. set (d:=profile k z) in *. set (r:=amount k z) in *.
 split.
 - intros (P & T & F). split;[exact P|]. split.
   + intros u U. exact (proj1 (left_iff k z m u K H A B P U) (T u U)).
   + exact (fun l L _=>F l L).
 - intros (P & T & F).
   assert (W:forall u,u<=maxAge m -> individualTests d r u).
   { intros u U. exact (proj2 (left_iff k z m u K H A B P U) (T u U)). }
   split;[exact P|]. split;[exact W|].
   intros l L. destruct (le_dec (k+2*i+16) (speed (S i)*(1+2*l+3))) as [Y|Y];[|exact (F l L Y)].
   assert (Fund:forall v,S (1+4*l)<=v<=1+4*l+3 -> rowFund d r v).
   { intros v U. assert (V:v<=maxAge m) by (unfold maxAge;lia).
     exact (fund_range d r m v D R B P V (W v V)). }
   exists (childH k i),(childH k i),0.
   apply (precise_hit k i (rowClass z) (span k i) 0 0 0 r (1+4*l)
      ltac:(lia) ltac:(unfold i,rowIndex;lia) J U0 D
     (Fund (S (1+4*l)) ltac:(lia)) (Fund (S (S (1+4*l))) ltac:(lia))
     (proj1 (row_hit d r _ R B Fund)) A).
   replace (S (1+4*l)-S (1+4*l)/2) with (1+2*l) by
       (pose proof (Nat.div_mod (S (1+4*l)) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (S (1+4*l)) 2 ltac:(lia));lia).
   unfold childH,span,digits. rewrite Nat.mul_add_distr_l in Y. lia.
Qed.
End lin3e585_guard.

Module lin3e585_schedule.
Import lin3e573_guard lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e584_cash lin3e584_test lin3e584_pass lin3e585_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition entryDigits k y D q z :=
 initialCredit k z /\ exactCash (rowIndex z) (planned k y D q z).
Lemma first_entry k x y D q I :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 entryDigits k y D q 0.
Proof.
 intros K X Y C.
 destruct (initial_cash k x y I D q K X Y C) as [A B].
 split;[exact (take_credit k y D q 0 A B)|].
 rewrite initial_plan. exact (fourth_digits k x y I K X Y C).
Qed.
End lin3e585_schedule.

Module lin3e586_gain.
Import lin3e27_geo lin3e41_tow lin3e573_order lin3e570_row lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition ceiling P := (4^Z.of_nat P-(12*Z.of_nat P+16))/4.
Definition withinPrices P l c V m :=
 vL l c (9*Z.of_nat P+111)<=V /\
 lamNext l^Z.of_nat (m+2)*V<vL l c (ceiling P+1).
Lemma gain_terminal l m :
 gainAt l (maxAge m) (maxAge m/2)=lamNext l^Z.of_nat (m+2).
Proof.
 assert (A:(maxAge m/2=2*(m+2))%nat).
 { unfold maxAge. symmetry;apply (Nat.div_unique _ _ _ 0);lia. }
 unfold gainAt,lamNext. rewrite A.
 replace (maxAge m-2*(m+2))%nat with (2*(m+2))%nat by (unfold maxAge;lia).
 rewrite <-Z.pow_mul_r,Nat2Z.inj_mul by lia.
 change (Z.of_nat 2) with 2. rewrite Z.pow_mul_l. ring.
Qed.
Lemma price_order l c x y :
 2<=l -> (x<=y <-> vL l c x<=vL l c y).
Proof.
 intro H. unfold vL. rewrite <-Z.add_le_mono_r,<-Z.mul_le_mono_pos_l by lia. reflexivity.
Qed.
Lemma price_strict l c x y :
 2<=l -> (x<=y <-> vL l c x<vL l c (y+1)).
Proof.
 intro H. unfold vL. rewrite <-Z.add_lt_mono_r,<-Z.mul_lt_mono_pos_l by lia. lia.
Qed.
Theorem scalar_prices d r m :
 LvD d -> dlo d=9*Z.of_nat (dP d)+111 -> dM d=ceiling (dP d) ->
 (priceRange d r m <-> withinPrices (dP d) (dlam d) (dkap d) (capital d r) m).
Proof.
 intros D E H. pose proof (proj1 (proj2 D)) as L.
 unfold priceRange,withinPrices. rewrite E,H,(price_order _ (dkap d) _ _ L),(price_strict _ (dkap d) (rowPrice d r (maxAge m)) _ L).
 pose proof (mass_mark d r (maxAge m) (maxAge m/2) D
    ltac:(pose proof (Nat.Div0.mul_div_le (maxAge m) 2);lia)) as A.
 rewrite gain_terminal in A. rewrite <-A. reflexivity.
Qed.
End lin3e586_gain.

Module lin3e586_orbit.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e15_ucls lin3e267_class lin3e38_lvl lin3e20_zone lin3e566_law lin3e572_depth lin3e579_capital
 lin3e583_depth lin3e566_weight lin3e584_row lin3e584_cash lin3e586_gain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Record account := accountOf { sizeR : nat; scaleR : Z; offsetR : Z; totalR : Z }.
Definition advanceRow a :=
 let p:=sizeR a in let l:=scaleR a in
 accountOf (Pnx p) (lamNext l) (kapLv l (offsetR a) p)
    (childWeight p l (totalR a)).
Definition firstAccount k :=
 accountOf (PL k 4) (lamT 3) (kapT k 3) (childWeight (PL k 3) (lamT 2) (thirdBase k)).
Definition accountAt k z := Nat.iter z advanceRow (firstAccount k).
Definition fitsAccount a := withinPrices (sizeR a) (scaleR a) (offsetR a) (totalR a).
Definition represents a f :=
 sizeR a=dP (desc f) /\ scaleR a=dlam (desc f) /\ offsetR a=dkap (desc f) /\ totalR a=cash f.
Lemma advance_rep a f g I :
 represents a f -> routeLink I f g -> (1<=limit g)%nat -> represents (advanceRow a) g.
Proof.
 intros (P & L & C & E) T U.
 pose proof (route_cash I f g T U) as V. destruct T as ((B & Y & H) & _).
 unfold represents,advanceRow. cbn [sizeR scaleR offsetR totalR].
 rewrite P,L,C,E,B,Y,H,V. repeat split;reflexivity.
Qed.
Lemma profile_low k z :
 dlo (profile k z)=9*Z.of_nat (dP (profile k z))+111.
Proof.
 unfold profile. cbv beta iota zeta delta [descriptor dlo dP].
 unfold RloG. assert (E:ub (rowClass z)=3%N) by (destruct z;reflexivity).
 rewrite E. lia.
Qed.
End lin3e586_orbit.

Module lin3e587_inside.
Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e570_row lin3e579_age lin3e573_scan lin3e42_fast lin3e579_speed lin3e584_row lin3e584_plan
 lin3e585_age lin3e585_marks lin3e567_order lin3e522_pattern lin3e525_pass lin3e587_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma mark_in_range d r m u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r m -> u<=m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le (m) 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j (m) (m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.
Lemma fund_inside d r m u :
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z -> inRange d r m ->
 u<=m -> individualTests d r u -> rowFund d r u.
Proof.
 intros D R B F H [L A]. split.
 - split;[exact D|]. split;[pose proof (proj1 (proj1 R));lia|].
   unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (mark_in_range d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + exact (conj (mark_in_range d r m u j D B F H ltac:(lia)) (L j ltac:(lia))).
 - rewrite (proj1 (price_position d r u (proj1 (proj2 D)))). exact A.
Qed.
Lemma aligned_inside d r m u :
 LvD d -> dent d=false -> RegA (dP d) -> (0<=capital d r)%Z ->
 inRange d r m -> u<=m -> alignedScan d r u ->
 individualTests d r u.
Proof.
 intros D H R B F U A.
 pose proof (mark_in_range d r m u 0 D B F U (Nat.le_0_l _)) as Lo.
 pose proof (mark_in_range d r m u (u/2) D B F U (le_n _)) as Hi.
 pose proof (fun j J=>mark_in_range d r m u j D B F U J) as V.
 destruct D as (_ & _ & Cl & L & Land & _ & E & W & G & D0 & Hi0 & _ & _ & _ & Y).
 rewrite H in W. split.
 - intros j J. exact (Land _ (A j J) (V j J)).
 - assert (P:4<=dP d) by (pose proof (proj1 (proj1 R));lia).
   pose proof (A _ (le_n _)) as X.
   exact (any_pattern (dP d) P _ _ eq_refl E G (dcl d) (dk0 d) (dh d) (dc d)
     (valueAt d r u (u/2)) Cl ltac:(clear - Hi L P;lia) (Land _ X Hi) Y ltac:(clear - D0 Hi Hi0 L Lo P X;lia) X W).
Qed.
Lemma early_inside k z m u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> (0<=capital d r)%Z ->
 inRange d r m -> u<=m ->
 (individualTests d r u <-> leftTests k z u).
Proof.
 intros d r K H V B P U.
 destruct (profile_ok k z K H) as [D R].
 split;[intros [A F];exact (conj (fun l L _=>A l L) (fun _=>F))|].
 intros [A F]. split.
 - intros l L. destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-l+3))) as [J|J].
   + pose proof (mark_in_range d r m u l D B P U L) as W.
     pose proof (proj1 (proj2 (proj2 (proj2 (proj2 D))))) as Land.
     exact (Land _ (proj2 (mark_date k z u l K H V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) J) W).
   + exact (A l L J).
 - destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-u/2+3))) as [J|J].
   + exact (proj2 (aligned_inside d r m u D eq_refl R B P U (proj2 (scan_date k z u K H V) J))).
   + exact (F J).
Qed.
End lin3e587_inside.

Module lin3e588_cost.
Import lin3e27_geo lin3e41_tow lin3e573_order lin3e570_row lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan lin3e584_test lin3e585_age
 lin3e555_order lin3e586_gain lin3e586_orbit lin3e587_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sectionCost a h :=
 let P:=sizeR a in let l:=scaleR a in let c:=offsetR a in let V:=totalR a in
 (vL l c (9*Z.of_nat P+111)<=V /\
 gainAt l (h-1) ((h-1)/2)*V<vL l c (ceiling P+1))%Z.
Definition rowAt k z h := rowDataOf (profile k z) (amount k z) h (altitude k z).
Definition linked k z := represents (accountAt k z) (rowAt k z 0).
Definition ready k z := initialCredit k z /\ startDigits k z /\ linked k z.
Definition billFor k I z h :=
 z<=k /\ altitude k (S z)+3<=I /\ sectionCost (accountAt k z) h.
Theorem cost_exact k z h :
 60<=k -> z<=k -> linked k z ->
 (sectionCost (accountAt k z) h <-> inRange (profile k z) (amount k z) (h-1)).
Proof.
 intros K Z0 (P & L & C & E).
 unfold sectionCost. rewrite P,L,C,E. cbv beta iota zeta delta [desc cash base rowAt].
 set (d:=profile k z) in *. set (r:=amount k z).
 pose proof (proj1 (profile_ok k z K Z0)) as D.
 pose proof (proj1 (proj2 D)) as H.
 unfold inRange. pose proof (profile_low k z) as A. fold d in A. rewrite A.
 rewrite (price_order _ (dkap d) _ r H),(price_strict _ (dkap d) (rowPrice d r (h-1)) _ H).
 rewrite <-(mass_mark d r (h-1) ((h-1)/2) D
   ltac:(pose proof (Nat.Div0.mul_div_le (h-1) 2);lia)). reflexivity.
Qed.
End lin3e588_cost.

Module lin3e588_part.
Import lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e565_seed lin3e565_tail lin3e579_speed lin3e270_range lin3e581_range lin3e584_row
 lin3e584_plan lin3e585_origin lin3e581_paid lin3e585_hit lin3e585_marks lin3e585_guard lin3e587_inside lin3e583_four lin3e582_route lin3e588_cost.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition earlyPart k z h :=
 (forall u,u<h -> leftTests k z u) /\
 (forall l,5+4*l<=h -> ~feeReady k (rowIndex z) l ->
   lin3e581_paid.accepts (dP (profile k z)) (hitAt (profile k z) (amount k z) (1+4*l))).
Lemma part_le k z m h : m<=h -> earlyPart k z h -> earlyPart k z m.
Proof.
 intros H [U F]. split;[intros u L;apply U;lia|intros l L;apply F;lia].
Qed.
Lemma part_blocks k z h :
 9<=h -> earlyPart k z h -> beforeAlignment k z (thirdLength h).
Proof.
 intros H [U F]. pose proof (proj1 (third_tail h H)).
 unfold thirdDate in *. split;[intros u L;apply U;unfold maxAge in L;lia|intros l L;apply F;lia].
Qed.
Lemma part_funds k I z h :
 60<=k -> 0<h -> ready k z -> billFor k I z h ->
 earlyPart k z h ->
 forall u,u<h -> rowFund (profile k z) (amount k z) u.
Proof.
 intros K H [C [A L]] [Z0 [J Q]] F u U.
 destruct (profile_ok k z K Z0) as [D R].
 pose proof (proj1 (cost_exact k z h K Z0 L) Q) as B.
 apply (fund_inside _ _ (h-1) u D R (proj1 C) B ltac:(lia)).
 apply (proj2 (early_inside k z (h-1) u K Z0 A (proj1 C) B ltac:(lia))).
 exact (proj1 F u U).
Qed.
Theorem part_charge k z :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> ready k z -> earlyPart k z 5 ->
 (forall u,1<=u<=4 -> rowFund d r u) -> initialBill d r.
Proof.
 intros d r K H [C [A _]] [_ F] W.
 destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U0 & _).
 set (i:=rowIndex z) in *.
 pose proof (row_hit d r 1 R (proj1 C) (fun h L=>W h ltac:(lia))) as Q.
 split;[exact W|]. split;[|exact (proj2 Q)].
 apply (accepted_route _ _ _ Q).
 destruct (le_dec (k+2*i+16) (speed (S i)*(1+2*0+3))) as [Y|Y];[|exact (F 0 ltac:(lia) Y)].
 exists (childH k i),(childH k i),0.
 apply (precise_hit k i (rowClass z) (span k i) 0 0 0 r 1 ltac:(lia)
    ltac:(unfold i,rowIndex;lia) J U0 D (W 2 ltac:(lia)) (W 3 ltac:(lia)) (proj1 Q) A).
 change (S (childH k i)<=speed (S i)*1+digits i).
 unfold childH,span,digits. rewrite Nat.mul_add_distr_l in Y. lia.
Qed.
End lin3e588_part.

Module lin3e591_transfer.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e566_weight lin3e302_pure lin3e302_slope.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT cT lin3e38_lvl.PL mZ lin3e35_kap.P0K lin3e35_kap.PbK.
Definition gainDown l := slope l 0 0*muL l*l^3.
Definition offsetAt h l V A := exists q,15*V= -(l-1)*A+q*mZ h.
Lemma slope_origin l h P :
 (h<P)%nat -> exists t,
 slope l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5))=
 slope l 0 0+t*mZ h.
Proof.
 intro H. destruct (pow4_div (S h) P H) as [u U].
 destruct (pow4_div (S h) (2*P+5) ltac:(lia)) as [v V].
 change (4^Z.of_nat P=u*mZ h) in U.
 change (4^Z.of_nat (2*P+5)=v*mZ h) in V.
 rewrite U,V.
 exists ((lamNext l-1)*2*v*(128*(u*mZ h)*(l*muL l^3)-(128*(u*mZ h)+1+4*l)*muL l^2)
    +128*u*muL l^2-lamNext l*128*u*muL l^2).
 unfold slope. ring.
Qed.
Lemma offset_child h P l V A :
 (h<P)%nat -> offsetAt h l V A ->
 offsetAt h (lamNext l) (childWeight P l V) (gainDown l*A).
Proof.
 intros H [q E]. destruct (slope_origin l h P H) as [t T].
 unfold childWeight,factor,lin3e302_pure.multiplier. rewrite T.
 assert (L:lamNext l-1=spread l*(l-1)) by (unfold spread,lamNext,muL;ring).
 exists (spread l*muL l*l^3*(slope l 0 0*q+t*(15*V))).
 rewrite L. unfold gainDown.
 replace (15*(spread l*(slope l 0 0+t*mZ h)*(muL l*(l^3*V)))) with
    (spread l*muL l*l^3*(slope l 0 0+t*mZ h)*(15*V)) by ring.
 rewrite E. ring.
Qed.
End lin3e591_transfer.

Module lin3e591_orbit.
Import lin3e27_geo lin3e39_inst lin3e565_tail lin3e38_lvl lin3e267_law lin3e35_kap lin3e41_fin lin3e20_zone lin3e566_law lin3e566_weight lin3e568_cut
 lin3e550_first lin3e584_row lin3e586_orbit lin3e567_pair lin3e567_identify lin3e522_origin lin3e591_transfer lin3e522_turn lin3e538_size
 lin3e516_value lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT cT PL lin3e9_inv.mZ P0K PbK.
Fixpoint adjustment z :=
 match z with
 | O=>gainDown (lamT 2)*scaled4 8 1
 | S i=>gainDown (lamT (S (rowIndex i)))*adjustment i
 end.
Definition impulse k := 87+30*p4 k.
Lemma first_offset k x y h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y -> (2*S h<=P0K k)%nat ->
 offsetAt h (lamT 2) (thirdBase k) (scaled4 8 1*impulse k).
Proof.
 intros K X Y J.
 assert (B:(0<thirdLength x)%nat) by (pose proof (proj1 (proj2 Y));lia).
 pose proof (lin3e597_mass.mass_regular k x 0 ltac:(lia) X B) as V.
 rewrite (lin3e597_mass.formula_regular k x 0 ltac:(lia) X B),(lin3e597_mass.budget_regular k x 0 ltac:(lia) X B) in V.
 unfold thirdPrice in V. rewrite Z.pow_0_r,Z.mul_1_l in V.
 destruct (lin3e597_res.transfer_regular k 3 1 h ltac:(lia) J) as (u & v & _ & F).
 exists v. rewrite <-V.
 assert (A:scaled4 8 1*impulse k=tilt k 3 1).
 { unfold scaled4,impulse,tilt,lin3e522_turn.stretched,variation.
   rewrite <-Z.mul_assoc,<-Z.mul_assoc. rewrite (Z.mul_comm (bump 8)). reflexivity. }
 rewrite A. exact F.
Qed.
Lemma account_fields k z :
 sizeR (accountAt k z)=PL k (S (S (rowIndex z))) /\
 scaleR (accountAt k z)=lamT (S (rowIndex z)).
Proof.
 induction z as [|z [B A]];[split;reflexivity|].
 change (Pnx (sizeR (accountAt k z))=PL k (S (S (S (rowIndex z)))) /\
    lamNext (scaleR (accountAt k z))=lamT (S (S (rowIndex z)))).
 rewrite B,A,PL_S,lamT_S. split;reflexivity.
Qed.
Theorem account_offset k x y h z :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat ->
 offsetAt h (lamT (S (rowIndex z))) (totalR (accountAt k z)) (adjustment z*impulse k).
Proof.
 intros K X Y J L. induction z as [|z IH].
 - change (offsetAt h (lamT 3) (childWeight (PL k 3) (lamT 2) (thirdBase k))
      (gainDown (lamT 2)*scaled4 8 1*impulse k)).
   rewrite lamT_S,<-Z.mul_assoc.
   exact (offset_child h (PL k 3) _ _ _ (Nat.lt_le_trans _ _ _ L (sizes_grow k 1))
      (first_offset k x y h K X Y J)).
 - change (offsetAt h (lamT (S (S (rowIndex z))))
     (childWeight (sizeR (accountAt k z)) (scaleR (accountAt k z)) (totalR (accountAt k z)))
     (gainDown (lamT (S (rowIndex z)))*adjustment z*impulse k)).
   destruct (account_fields k z) as [P E]. rewrite P,E,lamT_S,<-Z.mul_assoc.
   exact (offset_child _ _ _ _ _ (Nat.lt_le_trans _ _ _ L (sizes_grow k (rowIndex z))) IH).
Qed.
End lin3e591_orbit.

Module lin3e591_mark.
Import lin3e9_inv lin3e27_geo lin3e41_tow lin3e110_c0 lin3e573_order lin3e555_order lin3e591_transfer.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL mZ lin3e35_kap.P0K lin3e35_kap.PbK.
Lemma center_mark l c r y g a h :
 Z.Even l -> (c+(l-1)*y) mod mZ h=0 ->
 offsetAt h l (vL l c r) (g*a) ->
 exists u,15*(y-r)=g*a+u*mZ h.
Proof.
 intros [q Q] C [v V].
 pose proof (mZ_pos h) as H.
 apply Z.mod_divide in C;[|lia]. destruct C as [s S0].
 assert (A:((l-1)*(15*(y-r)-g*a)) mod mZ h=0).
 { replace ((l-1)*(15*(y-r)-g*a)) with ((15*s-v)*mZ h).
   - apply Z.mod_mul. lia.
   - replace ((15*s-v)*mZ h) with (15*(s*mZ h)-v*mZ h) by ring.
     rewrite <-S0. replace (v*mZ h) with (15*vL l c r+(l-1)*(g*a)) by lia.
     unfold vL. ring. }
 assert (O:Z.odd (l-1)=true) by (apply Z.odd_spec;exists (q-1);lia).
 pose proof (odd_cancel _ _ (S h) O A) as B.
 change ((15*(y-r)-g*a) mod mZ h=0) in B.
 apply Z.mod_divide in B;[|lia]. destruct B as [t T].
 exists t. lia.
Qed.
Lemma gain_offset d r u j h a :
 LvD d -> (j<=u)%nat -> offsetAt h (dlam d) (capital d r) a ->
 offsetAt h (dlam d) (vL (dlam d) (dkap d) (valueAt d r u j)) (gainAt (dlam d) u j*a).
Proof.
 intros D L [v V]. exists (gainAt (dlam d) u j*v).
 fold (capital d (valueAt d r u j)).
 rewrite (mass_mark _ _ _ _ D L).
 rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc,V. ring.
Qed.
End lin3e591_mark.

Module lin3e591_price.
Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e579_speed lin3e38_lvl lin3e267_law lin3e35_kap lin3e572_depth lin3e579_capital
 lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e555_order lin3e588_cost lin3e9_unit lin3e591_orbit lin3e591_mark.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT cT PL mZ P0K.
Definition markFactor z u j :=
 gainAt (lamT (S (rowIndex z))) u j*adjustment z.
Lemma center_offset k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 exists q,15*(cT k (S (rowIndex z))-valueAt (profile k z) (amount k z) u j)=
   markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K X Y J H Z0 (_ & _ & _ & V) L.
 pose proof (account_offset k x y h z K X Y J H) as E.
 rewrite V in E. cbv beta iota zeta delta [cash desc base rowAt] in E.
 assert (B:(2*S h<=PbK k)%nat) by (unfold PbK;lia).
 set (i:=S (rowIndex z)) in *.
 unfold markFactor. fold i. rewrite <-Z.mul_assoc.
 apply (center_mark (lamT i) (kapT k i) _ _ _ _ h (scale_even i) (res_tower k h i ltac:(lia) B)).
 exact (gain_offset (profile k z) (amount k z) _ _ _ (adjustment z*impulse k)
        (proj1 (profile_ok k z K Z0)) L E).
Qed.
Theorem marker_formula k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 let i:=rowIndex z in let d:=profile k z in
 exists q,15*(AP (dP d)-(valueAt d (amount k z) u j-3))=
   15*target k i+markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K X Y J H Z0 V L i d.
 destruct (center_offset k x y z u j h K X Y J H Z0 V L) as [q T].
 destruct (small_target k h i ltac:(lia) ltac:(unfold PbK;lia) ltac:(lia)) as [b U].
 unfold yT in U. change (AP (dP d)-(cT k (S i)-3)=target k i+b*mZ h) in U.
 fold i d in T. exists (15*b+q).
 rewrite Z.mul_add_distr_r,<- (Z.mul_assoc 15 b (mZ h)). lia.
Qed.
End lin3e591_price.

Module lin3e591_hit.
Import lin3e9_inv lin3e570_row lin3e573_land lin3e570_slots lin3e570_block lin3e229_hit lin3e271_full lin3e38_lvl lin3e267_law lin3e35_kap
 lin3e581_range lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e588_cost lin3e9_unit lin3e591_orbit lin3e591_price lin3e38_sz lin3e35_hcr
 lin3b1_jump.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ P0K.
Lemma hit_shift P b c d : RegSz P ->
 hitY P b c d=(AP P-(b-3))+4*(AP P-(c-3))+19+4^Z.of_nat (S P)*(32*(d-b)-2).
Proof.
 intro R. rewrite (AP_R P R).
 pose proof (pow4_L P) as T.
 replace (6*Z.of_N (LpN P)) with (2*4^Z.of_nat (S P)-2) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold hitY. ring.
Qed.
Lemma combine_markers P b c d m A B T V q r w :
 RegSz P -> 4^Z.of_nat (S P)=w*m ->
 15*(AP P-(b-3))=15*T+A*V+q*m ->
 15*(AP P-(c-3))=15*T+B*V+r*m ->
 exists t,15*hitY P b c d=15*(5*T+19)+(A+4*B)*V+t*m.
Proof.
 intros R W X Y. exists (q+4*r+15*w*(32*(d-b)-2)).
 rewrite hit_shift,W by exact R.
 replace (15*(AP P-(b-3)+4*(AP P-(c-3))+19+w*m*(32*(d-b)-2))) with
   (15*(AP P-(b-3))+4*(15*(AP P-(c-3)))+15*19+15*w*m*(32*(d-b)-2)) by ring.
 rewrite X,Y. ring.
Qed.
Definition pairFactor z u :=
 markFactor z (S u) (S u/2)+4*markFactor z (S (S u)) (S (S u)/2).
Theorem hit_formula k x y z u h :
 let d:=profile k z in let r:=amount k z in
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 exists q,15*hitAt d r u=15*bill k (rowIndex z)+pairFactor z u*impulse k+q*mZ h.
Proof.
 intros d r K X Y J H Z0 V F G.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k x y z (S u) (S u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [q Q].
 destruct (marker_formula k x y z (S (S u)) (S (S u)/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S (S u)) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 unfold hitAt,feeAt.
 rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
 rewrite hit_closed by exact (proj1 R).
 exact (combine_markers _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R) W Q B).
Qed.
End lin3e591_hit.

Module lin3e592_square.
Import lin3e27_geo lin3e39_inst lin3e41_fin lin3e40_w4 lin3e508_dist lin3e555_order lin3e579_speed lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lamT p4.
Definition squareAt i := (speed i * speed i)%nat.
Lemma square_step i : squareAt (S i)=(4*squareAt i)%nat.
Proof.
 unfold squareAt,speed. rewrite Nat.pow_succ_r by lia. ring.
Qed.
Lemma quad_times n m : p4 (n*m)=p4 m^Z.of_nat n.
Proof.
 induction n as [|n IH];[reflexivity|].
 rewrite Nat.mul_succ_l,quad_plus,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Theorem square_scale i : 4*lamT i<=p4 (squareAt i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|].
 rewrite square_step,quad_times,lamT_S.
 pose proof (lamT_ge i).
 change (4*lamNext (lamT i)<=p4 (squareAt i)^4).
 transitivity ((4*lamT i)^4);[|apply Z.pow_le_mono_l;lia].
 replace (4*lamNext (lamT i)) with ((2*lamT i*muL (lamT i))^2) by (unfold lamNext;ring).
 replace ((4*lamT i)^4) with ((16*lamT i*lamT i)^2) by ring.
 apply Z.pow_le_mono_l. unfold muL. nia.
Qed.
Lemma square_gain i u j : (j<=u)%nat ->
 1<=gainAt (lamT i) u j<=p4 (u*squareAt i).
Proof.
 intro J. pose proof (square_scale i). pose proof (lamT_ge i).
 set (l:=lamT i) in *. set (b:=p4 (squareAt i)) in *.
 unfold gainAt. rewrite quad_times. fold b.
 assert (L:1<=muL l<=b) by (unfold muL;lia).
 split.
 - enough (0<muL l^Z.of_nat j*l^Z.of_nat (u-j)) by lia.
   apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;lia.
 - replace (Z.of_nat u) with (Z.of_nat j+Z.of_nat (u-j)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg;
    first [apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
Qed.
End lin3e592_square.

Module lin3e592_base.
Import lin3e27_geo lin3e39_inst lin3e302_slope lin3e508_dist lin3e555_order lin3e579_speed lin3e584_row lin3e591_transfer lin3e591_orbit
 lin3e591_price lin3e591_hit lin3e592_square lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lamT p4.
Definition lock z u := (speed (S (rowIndex z))*(u/2+1))%nat.
Lemma quad_div a b : (a<=b)%nat -> (p4 a|p4 b).
Proof.
 intro H. replace b with (b-a+a)%nat by lia. rewrite quad_plus.
 exists (p4 (b-a)). reflexivity.
Qed.
Lemma transfer_div i : (p4 (speed (S i))|gainDown (lamT i)).
Proof.
 destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 replace (speed (S i)) with (speed i+speed i)%nat by
    (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 rewrite quad_plus. unfold gainDown.
 exists (slope (lamT i) 0 0*muL (lamT i)*q^2*lamT i).
 rewrite Q. ring.
Qed.
Lemma start_div z : (p4 (speed (S (rowIndex z)))|adjustment z).
Proof.
 destruct z as [|z];apply Z.divide_mul_l;
 [exact (transfer_div 2)|exact (transfer_div (S (rowIndex z)))].
Qed.
Theorem mark_div z u j : (j<=u/2)%nat -> (p4 (lock z u)|markFactor z u j).
Proof.
 intro H. set (i:=S (rowIndex z)).
 assert (B:(p4 (u/2*speed i)|lamT i^Z.of_nat (u-j))).
 { pose proof (Nat.Div0.mul_div_le u 2).
   destruct (scale_fours i) as [q E]. rewrite <-p4_eq in E.
   rewrite quad_times. exists (q^Z.of_nat (u/2)*lamT i^Z.of_nat (u-j-u/2)).
   replace (Z.of_nat (u-j)) with (Z.of_nat (u/2)+Z.of_nat (u-j-u/2)) by lia.
   rewrite Z.pow_add_r,E,Z.pow_mul_l by lia. ring. }
 unfold lock,markFactor,gainAt. fold i.
 rewrite Nat.mul_add_distr_l,Nat.mul_1_r,(Nat.mul_comm (speed i)),quad_plus.
 destruct B as [b D]. destruct (start_div z) as [a A]. fold i in A.
 exists (muL (lamT i)^Z.of_nat j*b*a). rewrite A,D. ring.
Qed.
Lemma lock_le z u v : (u<=v)%nat -> (lock z u<=lock z v)%nat.
Proof.
 intro H. unfold lock. apply Nat.mul_le_mono_l. pose proof (Nat.div_le_mono u v 2 ltac:(lia) H). lia.
Qed.
Theorem pair_div z u : (p4 (lock z u)|pairFactor z u).
Proof.
 unfold pairFactor. apply Z.divide_add_r;[|apply Z.divide_mul_r].
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S u) ltac:(lia))) (mark_div z _ _ (le_n _))).
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S (S u)) ltac:(lia))) (mark_div z _ _ (le_n _))).
Qed.
End lin3e592_base.

Module lin3e592_gain.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e302_slope lin3e508_dist lin3e584_row lin3e538_size lin3e591_transfer lin3e591_orbit lin3e93_sweep
 lin3e592_square.
Local Open Scope Z_scope.
Local Opaque lamT p4.
Lemma gain_factored l :
 gainDown l=(l*muL l)^3*(1+4*l)*(1+l*muL l).
Proof. unfold gainDown,slope,lamNext. ring. Qed.
Lemma product_range a b m n : 1<=a<=m -> 1<=b<=n -> 1<=a*b<=m*n.
Proof. intros A B. split;[nia|apply Z.mul_le_mono_nonneg;lia]. Qed.
Lemma gain_size l b : 2<=l -> 4*l<=b -> 1<=gainDown l<=b^11.
Proof.
 intros L B. rewrite gain_factored.
 assert (M:1<=l*muL l<=b^2) by (unfold muL;nia).
 replace (b^11) with (((b^2)^3*b^2)*b^3) by ring.
 apply product_range.
 - apply product_range;[|nia].
   split;[enough (0<(l*muL l)^3) by lia;apply Z.pow_pos_nonneg;lia|apply Z.pow_le_mono_l;lia].
 - assert (b*b<=b*b*(b-1)) by nia. nia.
Qed.
Theorem square_down i :
 1<=gainDown (lamT i)<=p4 (11*squareAt i).
Proof. rewrite quad_times. exact (gain_size _ _ (lamT_ge i) (square_scale i)). Qed.
Definition area z := squareAt (S (rowIndex z)).
Lemma area_step z : area (S z)=(4*area z)%nat.
Proof. exact (square_step (S (rowIndex z))). Qed.
Lemma range_product a b m n : 1<=a<=p4 m -> 1<=b<=p4 n ->
 1<=a*b<=p4 (m+n).
Proof. rewrite quad_plus. apply product_range. Qed.
Theorem square_adjustment z :
 1<=adjustment z<=p4 (4*area z).
Proof.
 induction z as [|z IH].
 - destruct (scale_bound4 8 1) as [L U].
   assert (W:1<=scaled4 8 1<=p4 (width4 8 1)) by lia.
   pose proof (range_product _ _ _ (width4 8 1) (square_down 2) W) as [A B].
   split;[exact A|]. refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
   apply Nat.leb_le. vm_compute. reflexivity.
 - destruct (range_product _ _ _ _ (square_down (S (rowIndex z))) IH) as [A B].
   split;[exact A|]. refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
   rewrite area_step. unfold area. lia.
Qed.
End lin3e592_gain.

Module lin3e592_size.
Import lin3e508_dist lin3e584_row lin3e591_price lin3e591_hit lin3e93_sweep lin3e592_square lin3e592_gain.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Definition widthAt z u := ((u+4)*area z)%nat.
Definition envelope z u := (widthAt z (S (S u))+2)%nat.
Theorem mark_size z u j : (j<=u)%nat ->
 1<=markFactor z u j<=p4 (widthAt z u).
Proof.
 intro J. unfold widthAt. rewrite Nat.mul_add_distr_r.
 exact (range_product _ _ _ _ (square_gain (S (rowIndex z)) u j J) (square_adjustment z)).
Qed.
Lemma width_le z u v : (u<=v)%nat -> (widthAt z u<=widthAt z v)%nat.
Proof. intro H. apply Nat.mul_le_mono_r. lia. Qed.
Theorem pair_size z u : 1<=pairFactor z u<=p4 (envelope z u).
Proof.
 assert (A:forall n,(n/2<=n)%nat) by (intro n;pose proof (Nat.Div0.mul_div_le n 2);lia).
 pose proof (mark_size z (S u) _ (A _)).
 pose proof (mark_size z (S (S u)) _ (A _)).
 pose proof (quad_le _ _ (width_le z (S u) (S (S u)) ltac:(lia))).
 unfold pairFactor,envelope. rewrite quad_plus. change (p4 2) with 16. lia.
Qed.
Theorem factor_size z u j : (j<=u)%nat ->
 1<=markFactor z u j<=p4 (envelope z u).
Proof.
 intro J. destruct (mark_size z u j J) as [A B]. split;[exact A|].
 refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
 unfold envelope. pose proof (width_le z u (S (S u)) ltac:(lia)). lia.
Qed.
End lin3e592_size.

Module lin3e592_limit.
Import lin3e579_speed lin3e584_row lin3e592_square lin3e592_gain lin3e592_size lin3e585_marks lin3e592_base lin3e585_guard lin3e590_bound.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4.
Lemma speed_room z : 64+2*z<=speed (S (rowIndex z)).
Proof. rewrite row_speed. induction z as [|z IH];[reflexivity|]. rewrite Nat.pow_succ_r by lia. lia. Qed.
Lemma base_room z u : 2*rowIndex z+60<=lock z u.
Proof.
 unfold lock. rewrite Nat.mul_add_distr_l,Nat.mul_1_r.
 pose proof (speed_room z). unfold rowIndex in *. lia.
Qed.
Lemma mark_limit k z u j :
 j<=u/2 -> ~readyDigits k (rowIndex z) (u-j) -> lock z u<=k.
Proof.
 intros J H. unfold readyDigits in H. unfold lock.
 pose proof (speed_room z). pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Nat.mul_le_mono_l (u/2) (u-j) (speed (S (rowIndex z))) ltac:(lia)).
 rewrite Nat.mul_add_distr_l in H |- *. unfold rowIndex in *. lia.
Qed.
Lemma child_limit k z l :
 ~feeReady k (rowIndex z) l -> lock z (1+4*l)<=k.
Proof.
 intro H. unfold feeReady in H. unfold lock.
 replace ((1+4*l)/2) with (2*l) by (apply (Nat.div_unique _ _ _ 1);lia).
 pose proof (speed_room z). rewrite !Nat.mul_add_distr_l in H |- *.
 unfold rowIndex in *. lia.
Qed.
Definition extraWidth z u := envelope z u+2*rowIndex z+24.
Definition testWidth k z u := k+extraWidth z u-1.
Lemma extra_bounds z u :
 lock z u<=extraWidth z u /\ extraWidth z u<=8*(lock z u*lock z u).
Proof.
 unfold extraWidth,envelope,widthAt,area,squareAt.
 set (s:=speed (S (rowIndex z))) in *.
 assert (R:64+2*z<=s) by apply speed_room.
 assert (C:2*rowIndex z+26<=s) by (unfold rowIndex;lia).
 change (s*(u/2+1)<=(S (S u)+4)*(s*s)+2+2*rowIndex z+24 /\
  (S (S u)+4)*(s*s)+2+2*rowIndex z+24<=8*(s*(u/2+1)*(s*(u/2+1)))).
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 assert (J:u+6<=7*((u/2+1)*(u/2+1))) by nia.
 pose proof (Nat.mul_le_mono_r _ _ (s*s) J).
 pose proof (Nat.mul_le_mono_r (u/2+1) (u+6) s ltac:(lia)).
 assert (B:(u+6)*s<=(u+6)*(s*s)) by (apply Nat.mul_le_mono_l;nia).
 assert (D:s<=s*s*((u/2+1)*(u/2+1))) by nia.
 nia.
Qed.
End lin3e592_limit.

Module lin3e594_edge.
Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e587_edge lin3e587_inside lin3e594_prefix.
Local Open Scope nat_scope.
Lemma previous_saved d r u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r (u-1) -> j<=u/2 -> records d r u j.
Proof.
 intros D B W J. unfold records,saved,ledger,tagged. rewrite Forall_map,Forall_forall.
 intros i I. apply in_seq in I.
 apply (mark_in_range d r (u-1) (u-1) i D B W (le_n _)).
 pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
End lin3e594_edge.

Module lin3e601_four.
Import Individual62 lin3e550_first lin3e572_real lin3e573_guard lin3e577_embed lin3e583_link lin3e583_depth lin3e596_link lin3e596_reserve
 lin3e578_four lin3e597_link lin3e597_cut.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt lin3e582_path.shortPath lin3e366_train.valueD lin3e366_train.sizeD.
Definition startRows k x y d :=
 match d with 0=>secondData k x | 1=>thirdData k x | _=>fourthData k y end.
Theorem first_links k x y I :
 6<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=I ->
 forall l,l<2 -> routeLink I (startRows k x y l) (startRows k x y (S l)).
Proof.
 intros K X Y A [|[|l]] L.
 - pose proof (proj2 (reserve_prices k)).
   exact (prior_link _ _ _ (include_link _ _ _ (regular_link k x I ltac:(lia) X ltac:(lia)))).
 - exact (prior_link _ _ _ (regular_third_link k x y I K X Y A)).
 - lia.
Qed.
End lin3e601_four.

Module lin3e616_exact.
Import Individual62 lin3e588_cost lin3e41_tow lin3e570_row lin3e572_depth lin3e573_order lin3e579_capital lin3e584_plan lin3e584_row lin3e586_gain
 lin3e586_orbit lin3e587_edge.
Local Open Scope nat_scope.
Theorem exact_when_valid k z h :
 LvD (profile k z) -> linked k z ->
 (sectionCost (accountAt k z) h <-> inRange (profile k z) (amount k z) (h-1)).
Proof.
 intros D (P & L & C & E).
 unfold sectionCost. rewrite P,L,C,E. cbv beta iota zeta delta [desc cash base rowAt].
 set (d:=profile k z) in *. set (r:=amount k z).
 pose proof (proj1 (proj2 D)) as H.
 unfold inRange. pose proof (profile_low k z) as A. fold d in A. rewrite A.
 rewrite (price_order _ (dkap d) _ r H),(price_strict _ (dkap d) (rowPrice d r (h-1)) _ H).
 rewrite <-(mass_mark d r (h-1) ((h-1)/2) D
   ltac:(pose proof (Nat.Div0.mul_div_le (h-1) 2);lia)). reflexivity.
Qed.
End lin3e616_exact.

Module lin3e620_light.
Import Individual62 lin3e422_light lin3e582_path lin3e279_rows lin3e297_weight lin3e288_class lin3e552_max lin3e525_tick lin3e42_fast lin3e20_zone
 lin3e257_budget lin3e233_train lin3e366_train lin3e597_height lin3e565_seed lin3e41_tow lin3e584_plan lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e257_gate.outR lin3e230_cost.thirdGap lin3e93_sweep.p4 lin3e292_price.weight.
Lemma short_light d ds row ss r P :
 RegA P -> child_size (d::ds)=S (Pnx P) ->
 shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r.
Proof.
 revert d row ss r. induction ds as [|e ds IH]; intros d [[[rs G] [g|]] [gf|]] ss r A S0 T;try contradiction.
 - destruct ss;[|destruct T;contradiction].
   change (S (Pnx (dP d))=S (Pnx P)) in S0.
   assert (D:dP d=P) by (unfold Pnx in S0;lia). subst P.
   destruct T as (((B & _ & E) & _ & H & F) & _ & _ & L).
   pose proof (last_bounded _ _ _ B) as U. unfold lastPaid in E.
   rewrite E in U. pose proof (max_width _ (proj1 B)).
   unfold light_rows,light. cbn [brief]. apply weight_limit.
   + exact A.
   + lia.
   + exact (proj1 H).
   + rewrite Z2N.id by exact F. exact L.
 - destruct ss as [|u ss];[destruct T;contradiction|].
   exact (IH e u ss _ A S0 (proj2 (proj2 T))).
Qed.
End lin3e620_light.

Module lin3e681_scale.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e209_supply lin3e212_short lin3e223_place lin3e359_end lin3e373_cost
 lin3e476_step lin3e514_deficit lin3e565_seed lin3e584_plan lin3e584_row lin3e596_reserve lin3e597_height.
Local Open Scope nat_scope.
Local Opaque P0K altitude contactHeight reserve_at.
Lemma show_PL k i : PL k (S i)=Pnx (PL k i).
Proof. reflexivity. Qed.
Import lin3e472_room.
Lemma scale_large k : 7<=k -> (125607<=Z.of_nat (P0K k))%Z.
Proof.
 intro H. induction H;[rewrite seven_level;lia|].
 rewrite next_scale by lia. lia.
Qed.
Lemma scale_large6 k : 6<=k -> (31399<=Z.of_nat (P0K k))%Z.
Proof.
 intro H. induction H;[rewrite six_level;lia|].
 rewrite next_scale by lia. lia.
Qed.
End lin3e681_scale.

Module lin3e684_depth.
Import Individual62 lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e209_supply lin3e212_short lin3e223_place lin3e359_end lin3e373_cost
 lin3e476_step lin3e514_deficit lin3e565_seed lin3e573_guard lin3e584_plan lin3e584_row lin3e596_reserve lin3e521_scale lin3e681_scale.
Local Open Scope nat_scope.
Local Opaque P0K altitude lin3e597_height.contactHeight reserve_at.
Lemma price_at k z : dP (profile k z)=PL k (4+z).
Proof. reflexivity. Qed.
Lemma altitude_line k z :
 altitude k z+3*P0K k=2*PL k (4+z)+z+1.
Proof.
 induction z as [|z IH].
 - change (nextHeight k+3*P0K k=2*PL k 4+0+1).
   pose proof (jump_formula k) as J. fold (jump_at k) in J.
   destruct (reserve_prices k) as [A B].
   unfold next_size,end_size,tsize in J.
   unfold thirdSize,upstairs,upperP,Pnx,PK in A,B.
   cbn [PL]. unfold Pnx,PK. lia.
 - change (dvHeight (dP (profile k z)) (altitude k z)+3*P0K k=2*PL k (4+S z)+S z+1).
   rewrite successive_height,price_at,(Nat.add_succ_r 4 z),show_PL. unfold Pnx. lia.
Qed.
End lin3e684_depth.
