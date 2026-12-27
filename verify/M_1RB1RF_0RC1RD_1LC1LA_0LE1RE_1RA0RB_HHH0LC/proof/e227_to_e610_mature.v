(* 23 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut
 e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval e12_to_e40_clsx e17_to_f74_low e184_to_e227_upper e196_to_e205_collision e197_to_e213_contact
 e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e22_to_e55_even e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e35_to_e702_cancel e36_to_e78_old e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow
 e503_to_e538_tests e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e93_to_e612_life.
From L3 Require lin3e368_origin lin3e498_band.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e227_above.
Import lin3e17_val lin3r_rules lin3r_round lin3d27_death lin3c3_marker lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK
 lin3e115_entry lin3e216_room lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e9_inv lin3e220_front lin3e221_blocks lin3e221_place lin3e223_place
 lin3e223_token lin3e223_lower lin3e205_turn lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition underToken l Xs X y r :=
 lin3w_wipe.CHr (ls (ls l (btoks Xs)) (btoks [X])) [2;y] [Tp] r.
Definition savedRear y r := mk6 *> [S0]^^(y-2) *> mk6 *> r.
Theorem place_above ka nn b t X y l r :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', underToken (two_more ka b l) (blocks ka (i4K ka b) t) X y r -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (savedRear y r) c'.
Proof.
 intros K F J A E U H0 i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (enable_down _ _ _ 2 K E ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D).
 set (X1:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X1 Xs in L,EX,EY.
 destruct (place_last ka nn b l [2;y] [Tp] r X1 Xs X t g w (remT ka i 2)
    K F J ltac:(repeat constructor;lia) eq_refl L EX EY X0 ltac:(rewrite EX;exact H) D
    (proj1 E) (proj2 E) G) as (Bs & z & Y & Z0 & Run).
 fold (i6K ka b) in Y,Z0,Run. fold i in Y,Z0,Run,W,T.
 pose proof (decode_old ka i t Bs Y) as B. subst Bs.
 assert (Q:z=Z.to_N (tokJ ka i (2+t))) by (clear - Z0;lia). subst z.
 fold w in W. split;[exact W|].
 exists (walking ka (b+2) (S t) (Placed w) l (savedRear y r)).
 split.
 - unfold underToken. rewrite !lin3d27_death.CHr_ls.
   replace (rev (X1::Xs++[X])) with (X::blocks ka (i4K ka b) t) in Run.
   2:{ change (X::blocks ka (i4K ka b) t=rev ((X1::Xs)++[X])).
       rewrite rev_app_distr. reflexivity. }
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS,savedRear. rewrite !Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   rewrite dts_train in Run by (unfold PK;lia).
   rewrite lin3e205_turn.peel in Run by exact H0.
   exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
End lin3e227_above.

Module lin3e227_cycle.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e222_child lin3e221_blocks lin3e221_place lin3e221_loop
 lin3e223_place lin3e223_token lin3e223_cycle lin3e224_rear lin3e227_above lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem reenter n N k nn t X y l r :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka i t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c, underToken (pending ka N k l) (blocks ka (i4K ka b) t) X y r -[tm]->+ c /\
 PairInv n N (S k) (S t) (Placed w) l (savedRear y r) c.
Proof.
 intros ka b i I J F A T E U H w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place_above ka nn b t X y (pending ka N (S k) l) r K F A T E U H)
    as (V & c & P & W).
 split;[exact V|]. exists c. rewrite (split_pending _ _ _ _ I J).
 split;[exact P|]. unfold PairInv. cbv zeta. fold ka.
 rewrite (proj1 (base_next _ _ I)). split;[lia|exact (conj J W)].
Qed.
Theorem reenter_cycle n N k nn t X y l r :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 token_floor ka (i4K ka b) t -> gates ka i t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let w:=lowerGap ka i t X in let g:=cycleRear ka i t w in
 let src:=underToken (pending ka N k l) (blocks ka (i4K ka b) t) X y r in
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists c s m,
 PairInv n N (S k) (S t) (Placed w) l (savedRear y r) c /\
 carryData ka i t s m /\ src -[tm]->+ c /\
 c -[tm]->+ ascent ka (pending ka N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g (savedRear y r).
Proof.
 intros ka b i I J F A T G U H w g src.
 destruct (reenter n N k nn t X y l r I ltac:(unfold fourMore in J;lia) F
   ltac:(fold ka b;lia) T (proj1 (proj1 G)) U H) as (V & c & P & W).
 assert (L:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (finish_cycle n N k nn t w l (savedRear y r) c (upperP ka)
   I J F A G L V W) as (B & _ & s & m & M & Q).
 split;[exact B|]. exists c,s,m. exact (conj W (conj M (conj P Q))).
Qed.
End lin3e227_cycle.

Module lin3e231_mass.
Import lin3e17_val lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e213_train lin3d31_death lin3d0_closure lin3e107_cons
 lin3e107_cfold lin3d14_kappa lin3e82_word lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma absorb_cost q p W m X k :
 length W=S q ->
 (forall l r,
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0] X) (tc t1 *> r)) ->
 k + cl K1 [0] X <= m + 9*S q + 19 + 6*Lp p + trainMass p.
Proof.
 intros L H.
 pose proof (conserve_R m (enc (2::dg W)) ([S0]^^(6*Lp p)++trainL (dts p)++DdE)
   k (lin3e82_word.regP [0] X) (tc t1)) as A.
 specialize (A ltac:(intros l r;rewrite !Str_app_assoc,<-trainR_L;exact (H l r))).
 rewrite !length_app,lpow_length,<-dts_dtsN,trainL_len,rl_enc in A.
 change (length DdE) with 14 in A.
 cbn [length dsum] in A. rewrite dg_len',L in A.
 pose proof (dsum_dg_le W) as D. rewrite L in D.
 change (k+(rl (lin3e82_word.regP [0] X)+length (tc t1))<=m+9*S q+19+6*Lp p+tlenN (dtsN p)).
 lia.
Qed.
End lin3e231_mass.

Module lin3e231_size.
Import lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e17_any lin3e190_merge lin3e38_lvk lin3e213_train lin3e216_room
 lin3e38_sz lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e225_short lin3e225_born lin3d31_death lin3d0_closure lin3e226_train
 lin3e226_descent lin3e82_word lin3e231_mass lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma incoming_limit ka d y :
 (3<=ka)%nat -> upperOK ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (_ & _ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Lemma counter_stop q d B p A t c : collisionData q d B p A t c -> Z.of_nat t<=Z.of_nat B.
Proof.
 intros (W & h & b & L & (_ & _ & _ & _ & V & _) & _). unfold full in V. lia.
Qed.
Lemma token_bound q p W m X k :
 (10<=p<=q)%nat -> length W=S q -> length X=trainExit q p ->
 Z.of_nat m<=256*p4 q+3 ->
 (forall l r,
 cfgR l m (enc (2%nat::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0%nat] X) (tc t1 *> r)) ->
 exitToken (trainExit q p) (Ew X) X k<=16*p4 (trainExit q p).
Proof.
 intros J L T M A.
 pose proof (absorb_cost _ _ _ _ _ _ L A) as H.
 pose proof (Ew_ub X) as U. rewrite T,<-p4_eq,fourS in U.
 pose proof (mass_formula p) as G. pose proof (lin3e17_law.LpN_Z p) as B.
 rewrite LpN_eq,<-p4_eq,fourS in B.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S q)))) (trainExit q p) ltac:(unfold trainExit;lia)) as C.
 rewrite !fourS in C. unfold exitToken. rewrite fourS. lia.
Qed.
End lin3e231_size.

Module lin3e255_depth.
Local Open Scope nat_scope.
Definition turns d := 2^(d-3).
Lemma double_turns d : 3<=d -> turns (S d)=turns d+turns d.
Proof. intro H. unfold turns. replace (S d-3) with (S (d-3)) by lia. rewrite Nat.pow_succ_r by lia. lia. Qed.
End lin3e255_depth.

Module lin3e255_run.
Import lin3e34_tr lin3e41_tow lin3e228_loop lin3e227_relay lin3e255_clock lin3e255_tick lin3e224_class lin3e221_next lin3e224_margin.
Local Open Scope nat_scope.
Lemma window_tail ka i t j q :
 window ka i t (q+j) -> 2<=j -> window ka (i+8*q) (t+2*q) j.
Proof. unfold window,largeExp,margin,smallIndex. lia. Qed.
Lemma window_shrink ka i t j p :
 window ka i t j -> 2<=p -> p<=j -> window ka i t p.
Proof. unfold window,largeExp,margin,smallIndex. lia. Qed.
End lin3e255_run.

Module lin3e255_stride.
Import lin3e255_depth.
Local Open Scope nat_scope.
Lemma chunks_at_depth d : 3<=d -> 8*turns d=2^d.
Proof. intro H. unfold turns. change 8 with (2^3). rewrite <-Nat.pow_add_r. f_equal. lia. Qed.
End lin3e255_stride.

Module lin3e368_carry.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e35_size lin3e220_merge
 lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_cross lin3e221_place lin3e221_full lin3e222_values lin3e222_pair.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem carry_at ka nn b t w g L r c :
 let i:=i6K ka b in let j:=2+t in
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka i t -> childOK ka i j w -> (ccUK ka<=Z.of_nat g)%Z ->
 pairState ka b t (Placed w) (two_more ka b L) (olderGap ka g r) c ->
 (0<signedM ka i j w)%Z /\
 exists s m, childNumbers ka i j w s m /\
 c -[tm]->+ ascent ka L (blocks ka i t) s m g r.
Proof.
 intros i j K F Y (E & V & B) A G (X & W & ->).
 change (4100<=w) in W.
 set (R:=olderGap ka g r).
 pose proof (hl_K ka K) as H.
 destruct (cross_all ka nn b t L (trainS (PK ka) (N.of_nat w) R)
   (6*LpN (PK ka)) K F Y X E ltac:(clear - H;lia)) as (Z0 & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Z0,S1,U,D,P.
 destruct (regular_merge ka i j L (blocks ka i t) w R _ _ K ltac:(unfold j;lia)
   V B W Z0 S1 U D) as (rho & m & M & T).
 destruct (frozen_carry ka i j w rho m g L (blocks ka i t) r K W M A G) as (O & s & x & C & Q).
 split;[exact O|]. exists s,x. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ T Q)).
Qed.
End lin3e368_carry.

Module lin3e369_cycle.
Import lin3r_rules lin3e36_res lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e220_choice lin3e137_cnt lin3e222_child lin3e221_blocks
 lin3e221_place lin3e221_full lin3e221_loop lin3e222_values lin3e222_pair lin3e222_five lin3e223_cycle lin3e368_origin lin3e368_carry lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma unpack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 2*S k<=N -> slot n irr k t p l r c ->
 pairState ka (pairBase ka irr k) t p
 (two_more ka (pairBase ka irr k) (restAt ka irr N (S k) l)) r c.
Proof.
 intros ka N J (I & _ & H). rewrite <- (split_at _ _ _ _ _ I J). exact H.
Qed.
Lemma pack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 i0K ka+2<=firstIndex irr k -> 2*S k<=N ->
 pairState ka (pairBase ka irr k+2) t p (restAt ka irr N (S k) l) r c ->
 slot n irr (S k) t p l r c.
Proof.
 intros ka N I J H. unfold slot. fold ka. rewrite (proj2 (index_step _ _ _ I)).
 split;[unfold firstIndex in *;lia|exact (conj J H)].
Qed.
Theorem finish_at n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) w)%Z /\
 exists s m, childNumbers ka (i+6) (S (S (2+t))) w s m /\
 c -[tm]->+ ascent ka (restAt ka irr N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g r.
Proof.
 intros ka N b i I J F Y (A & B & C & D) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (next_test ka i t K A B C D) as T.
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
    pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
 { unfold b,pairBase,i6K,i,firstIndex in *;(clear - I b ka;lia). }
 destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
 destruct (L (S (S k)) ltac:(lia)) as (L2 & Y2 & I2).
 destruct (L (S (S (S k))) ltac:(lia)) as (L3 & Y3 & I3).
 replace (2*(S k-k)) with 2 in L1 by lia.
 replace (2*(S (S k)-k)) with 4 in L2 by (clear;lia).
 replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
 pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
 rewrite <-L1 in B,O.
 destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(clear - Y Y1 b ka;lia) B O H0) as (_ & _ & x & P & State1).
 rewrite L1 in State1.
 pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
 pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
 rewrite <-L2 in C.
 destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(clear - Y Y2 b ka;lia) C H1) as (_ & y & Q & State2).
 rewrite L2 in State2. fold w in State2.
 pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
 pose proof (unpack n irr (S (S (S k))) _ _ _ _ _ J S2) as H2.
 rewrite <-L3 in D,T.
 destruct (carry_at ka nn (pairBase ka irr (S (S (S k)))) (S (S t)) w g _ r y K F ltac:(lia) D T Pay H2) as (Sign & s & m & Numbers & Path).
 rewrite L3 in Sign,Numbers,Path.
 split;[exact Bound|]. split;[exact Sign|]. exists s,m.
 exact (conj Numbers (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Path))).
Qed.
End lin3e369_cycle.

Module lin3e369_relay.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e137_cnt lin3e222_child lin3e221_blocks lin3e221_place
 lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e223_eight lin3e224_rear lin3e227_asc lin3e227_relay lin3e368_origin
 lin3e369_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition RelayAt n irr k i t l r c :=
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k /\ 2*k<=cntA (S n) irr /\ relayIndex irr k i /\
 gates ka i t /\ gates ka j d /\
 exists s m u x, carryData ka i t s m /\ carryData ka j d u x /\
 c=ascent ka (restAt ka irr (cntA (S n) irr) k l) (blocks ka (j+6) (twoExtra d))
    u x (newGap ka j d s m) r.
Theorem relay_both n irr k i t nn l z z' Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> pairBase ka irr k+10<=nn ->
 gates ka h f -> upperStep ka i t z z' ->
 RelayAt n irr k i t l (denZ (upperP ka) z Rt) c ->
 exists mid dst w,
 slot n irr (S k) (S f) (Placed w) l (denZ (upperP ka) z' Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 RelayAt n irr (fourMore k) j d l (denZ (upperP ka) z' Rt) dst.
Proof.
 intros ka j d h f J F Y T H (I & _ & L & G & A & s & m & u & x & B & C & ->).
 fold ka j d f in I,G,A,B,C |- *.
 unfold relayIndex in L.
 assert (I0:i0K ka+2<=firstIndex irr k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=pairBase ka irr k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,pairBase,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,pairBase,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,pairBase;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,pairBase,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (H u x C) as Asc.
 set (r:=denZ (upperP ka) z' Rt).
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (from_ascent ka nn b f (restAt ka irr (cntA (S n) irr) (S k) l) u x _ _ _ _ _ Rt
   K F ltac:(lia) E3 M U (proj1 C) D Asc) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:slot n irr (S k) (S f) (Placed W) l r mid).
 { unfold slot. cbv zeta. fold ka. rewrite (proj2 (index_step _ _ _ I0)).
   split;[unfold firstIndex in *;lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 assert (E4:h=firstIndex irr k) by (unfold h,j,nextEight;lia). rewrite E4 in T.
 destruct (finish_at n irr k nn f W l r mid (upperP ka) I0 J F Y T Q V Inv)
   as (_ & _ & s' & m' & C' & Run).
 fold ka in C',Run. rewrite <-E4 in C',Run,T.
 exists mid. eexists. exists W. split;[exact Inv|]. split.
 - rewrite (split_at ka irr (cntA (S n) irr) k l I0 ltac:(unfold fourMore in J;lia)). exact P.
 - split;[exact Run|]. unfold RelayAt. cbv zeta. fold ka d h f.
   split;[unfold fourMore,firstIndex in *;lia|]. split;[exact J|]. split;[unfold relayIndex,fourMore,j,nextEight,firstIndex in *;lia|].
   split;[exact A|]. split;[exact T|]. exists u,x,s',m'. exact (conj C (conj C' eq_refl)).
Qed.
End lin3e369_relay.

Module lin3e371_drain.
Import lin3r_rules lin3c3_marker lin3e216_room lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_place lin3e223_lower lin3e224_cross lin3e225_short
 lin3e225_contact lin3e203_ret lin3e359_return lin3e371_end lin3e369_relay lin3e368_origin lin3e227_relay lin3e227_above lin3e224_merge lin3e224_class
 lin3e224_margin lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition throughD ka z := endHeight (qHigh ka) z.
Definition smallTrain ka z y f :=
 10<=z /\ z+5<=qHigh ka<=2*z /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z /\ power (throughD ka z)<=Z.of_nat f)%Z.
End lin3e371_drain.

Module lin3e369_depth.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_clock lin3e255_tick lin3e223_place
 lin3e224_margin lin3e221_loop lin3e228_capacity lin3e255_run lin3e221_next lin3e255_depth lin3e83_law lin3e36_res lin3e36_resK lin3e35_kap
 lin3e137_cnt lin3e368_origin lin3e369_relay.
Local Open Scope nat_scope.
Lemma window_both ka irr k i t j :
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 window ka i t j -> fitsK ka (pairBase ka irr k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,pairBase,PbK.
 unfold relayIndex in H. unfold margin,smallIndex,pK in B. lia.
Qed.
End lin3e369_depth.

Module lin3e498_cross.
Import lin3e17_val lin3t_round lin3b1_jump lin3r19_jump lin3e20_zone lin3e212_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place Znumtheory
 Zpow_facts lin3e38_fin lin3e32_lv2 lin3e12_inv2 lin3e17_valb lin3e224_cross lin3e498_band lin3e28_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition highWindow ka h k c :=
 Wok2 (upperP ka) h c=true /\
 mwin false (upperP ka) k h
 (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true.
Theorem window_cross ka s n G h k c :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 highBand ka d -> d mod mZ h=c -> highWindow ka h k c ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d (B & Band & _) C (Wo & Win). exact (high_cross ka h k c s n G K T B Band C Wo Win).
Qed.
End lin3e498_cross.

Module lin3e498_merge.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e212_merge lin3e9_unit lin3e9_inv lin3e222_child lin3e223_place lin3e223_lower Znumtheory
 Zpow_facts lin3e17_valb lin3e224_cross lin3e498_band lin3e498_cross lin3e224_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem moving_merge ka l Xs s n g y r h k c :
 3<=ka -> (s<=2*LpN (above ka))%N -> 4100<=y ->
 let d:=(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z in
 highBand ka d -> (d mod mZ h=c)%Z -> highWindow ka h k c ->
 exists rho m, highPaid ka d rho m /\
 ascent ka l Xs s n g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken s n) y r rho m.
Proof.
 intros K T Y d A C HW. unfold d in A,C |- *. rewrite upperSize in T,A,C |- *.
 set (G:=N.of_nat (afterChild ka g)).
 replace (Z.of_nat (afterChild ka g)) with (Z.of_N G) in A,C |- * by (unfold G;lia).
 destruct (window_cross ka s n G h k c K T A C HW) as (s1 & n1 & rho & m & (_ & _ & X) & M & H).
 exists rho,m. split;[exact H|].
 set (L:=ls l (btoks Xs)).
 specialize (X L (trainS (upperP ka) (N.of_nat y) r)).
 destruct (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat y)
    (ls L (btoks [bigToken s n])) r M ltac:(clear - Y;lia)) as (_ & _ & Run).
 replace (N.to_nat (N.of_nat y-4)) with (y-4) in Run by lia.
 assert (E:N.to_nat (bigSix ka)=6*Lp (upperP ka)).
 { unfold bigSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia. }
 cbn [trailR] in X. rewrite E in X.
 unfold G in X. rewrite Nat2N.id,lin3d31_orbit.phiO_N in X.
 unfold ascent,nextRear. rewrite upperSize.
 exact (evstep_progress_trans _ _ _ _ X Run).
Qed.
End lin3e498_merge.

Module lin3e499_contact.
Import lin3r_rules lin3e20_zone lin3e212_merge lin3e216_room lin3e214_ceiling lin3e104_cst lin3e212_cost lin3e220_boundary lin3e223_place
 lin3e224_cross lin3e224_merge lin3e38_fin lin3e225_short lin3e225_contact lin3e213_train lin3e213_contact lin3e498_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_band ka z d y :
 let q:=qHigh ka in
 (3<=ka)%nat -> (z+5<=q)%nat -> highBand ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 z ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros q K F (L & B & _) Y U D.
 assert (S1:SzOK (upperP ka)) by exact (szPL ka 1 K).
 assert (P:0<=d) by (unfold lo2K in L;lia).
 pose proof (merge_floor _ S1 d P) as A.
 pose proof (ceiling _ S1 d ltac:(unfold upperP,Pnx;lia)
   ltac:(unfold D02K in B;lia)) as C.
 replace (z+5)%nat with (S (S (S (S (S z))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 pose proof (four_pos z).
 unfold D,upperDebt,lin3e212_merge.debit,q. unfold q in T.
 rewrite high_eq in T |- *. rewrite !p4_eq in T,U,H |- *. clear - T U H A C Y. rewrite p4_eq in T. lia.
Qed.
Local Open Scope nat_scope.
Theorem contact_band ka z d y rho m l Xs X r :
 let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 3<=ka -> z+5<=q -> highBand ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 z)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 ready q D B /\
 highState ka l Xs X y r rho m -[tm]->* highContact ka d y l Xs X r.
Proof.
 intros q D B K Scale A H Y L.
 pose proof (short_band ka z d y K Scale A Y L) as R. fold q D in R.
 destruct (high_values _ _ _ _ _ H Y) as (J & E & M).
 fold q D B in J,E,M.
 pose proof (signed_contact q rho (N.to_nat m) (y-4) 0 (highLeft l Xs X) r J) as P.
 cbv zeta in P. rewrite E,M in P.
 destruct P as (Run & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & U).
 pose proof (four_pos q).
 split;[exact R|]. split;[apply U;clear - R H0;lia|exact Run].
Qed.
End lin3e499_contact.

Module lin3e372_price.
Import lin3e227_relay lin3e228_capacity lin3e224_cross lin3e371_drain lin3e371_end lin3e231_size lin3e214_end lin3e213_train lin3e213_contact
 lin3e225_short lin3e224_guard lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma end_limit q z D B :
 (10<=z)%nat -> (z+5<=q<=2*z)%nat ->
 p4 q<=2*D -> Z.of_nat B<=256*p4 q ->
 endToken q z D B<=16*p4 (endHeight q z).
Proof.
 intros L Scale H M.
 pose proof (base_range q).
 pose proof (compare_p4 (S (S (S z))) q ltac:(lia)) as U. rewrite !fourS in U.
 pose proof (scale_square z L) as X.
 assert (A:1000<=p4 z) by nia.
 assert (Pos:0<=trainOut q z D).
 { unfold trainOut. pose proof (trv_formula z (value q D)). assert (V:p4 z<=value q D) by (unfold value;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 z) ltac:(lia) V). lia. }
 pose proof (lin3e213_train.mass_formula z).
 assert (K:1000*p4 q<=p4 (z+q)).
 { rewrite p4plus. apply Z.mul_le_mono_nonneg_r;lia. }
 unfold endToken,endHeight,endValue,dvValue. rewrite !fourS. lia.
Qed.
End lin3e372_price.

Module lin3e500_price.
Import lin3e216_room lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e498_band lin3e499_contact lin3e372_price lin3e371_drain
 lin3e371_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma incoming_band ka d y :
 (3<=ka)%nat -> highBand ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Theorem train_price ka z b y f :
 (6<=ka)%nat -> smallTrain ka z y f -> highBand ka b ->
 endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y)<=16*p4 (throughD ka z).
Proof.
 intros H (Z0 & Q & Low & Cap & _) Guard.
 assert (K:(3<=ka)%nat) by lia.
 assert (Y:(4<=y)%nat).
 { pose proof (compare_p4 3 z ltac:(lia)) as B. change (64<=p4 z) in B. lia. }
 pose proof (short_band ka z b y K (proj1 Q) Guard Y Cap) as (D & _).
 exact (end_limit _ _ _ _ Z0 Q D (incoming_band ka b y K Guard
    ltac:(pose proof (compare_p4 z (qHigh ka) ltac:(lia));lia))).
Qed.
End lin3e500_price.

Module lin3e503_high.
Import lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e503_land lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exact_high ka d :=
 full_land (upperP ka) (Z.to_N d) /\ merge_test (upperP ka) (D02K ka) d.
End lin3e503_high.

Module lin3e503_class.
Import lin3e20_zone lin3e9_unit lin3e9_inv lin3e223_place lin3e38_k2 Znumtheory Zpow_facts lin3e38_fin lin3e12_inv2 lin3e12_unit2 lin3e498_band
 lin3e498_cross lin3e503_high lin3e503_cert lin3e503_back.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem cert_full ka d h k c :
 (3<=ka)%nat -> highBand ka d -> d mod mZ h=c ->
 highWindow ka h k c -> exact_high ka d.
Proof.
 intros K (B & Band & _) C (Wo & Win).
 set (P:=upperP ka).
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & _ & Lo & Range & Gap & D & _ & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[(clear;lia)|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Pos:0<=d) by (clear - Lo B;lia).
 assert (Land:LandP2 P (Z.to_N d)).
 { apply Wok2_land with (h:=h) (c:=c);[exact Wo| |].
   - rewrite Z2N.id by exact Pos. exact C.
   - rewrite Z2N.id by exact Pos. exact (Range _ V). }
 split;[exact (proj1 (land_iff P _ ltac:(unfold P,upperP,Pnx;(clear - P S0';lia))) Land)|].
 exact (from_certificate P ltac:(unfold P,upperP,Pnx;(clear - P S0';lia)) (KR P) (D02K ka) eq_refl D Hb
     k h c d Pos Land HH Band C Win).
Qed.
Theorem class_full ka d :
 (3<=ka)%nat -> highBand ka d -> d mod mZ (ka+5)=c2K ka -> exact_high ka d.
Proof.
 intros K B C. destruct (lvk2_K ka K) as (_ & _ & A & _ & _ & _ & _ & W & _).
 exact (cert_full ka d (ka+5) (ka+5) (c2K ka) K B C (conj A W)).
Qed.
Local Open Scope nat_scope.
End lin3e503_class.

Module lin3e371_row.
Import lin3b2_rle lin3c3_marker lin3e35_kap lin3e20_zone lin3e216_room lin3e223_place lin3e224_cross lin3e214_end lin3e213_train lin3e359_return
 lin3e371_end lin3e227_above lin3e227_start lin3e227_upper lin3e227_room lin3e224_guard lin3e228_capacity lin3e228_free lin3e42_fast lin3e25_body
 lin3e27_inv lin3e371_drain lin3e34_tr lin3e38_fin lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma upper_space ka z y :
 (3<=ka)%nat -> (10<=z)%nat -> p4 (S (throughD ka z))<=Z.of_nat y ->
 B0of (upperP ka) (M2K ka)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros K Z0 Y.
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - unfold M2K,upperP. pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - set (P:=upperP ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=S (throughD ka z))%nat).
   { unfold throughD,endHeight,qHigh,P. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H. rewrite fourS in Y.
   pose proof (four_pos P). nia.
Qed.
Local Open Scope nat_scope.
Definition stored e h r Rt := mk6 *> trainE e h r=den Rt 0inf.
Lemma store_train e h r v : Fin r ->
 exists Rt, stored e h r Rt /\
 forall ka, savedRear v (trainE e h r)=denZ (upperP ka) (zStart ka v) Rt.
Proof.
 intro F. assert (H:Fin (mk6 *> trainE e h r)).
 { unfold trainE. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact F. }
 destruct H as (Rt & E). exists Rt. split;[exact E|]. intro ka.
 change (savedRear v (trainE e h r)=denZ (upperP ka) [([N.of_nat (v-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id. unfold savedRear. rewrite E. reflexivity.
Qed.
End lin3e371_row.

Module lin3e787_first.
(* Placing and lifting over any word Ke. *)
Import Individual62 lin3r_rules lin3d27_death lin3e115_entry lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_blocks lin3e221_full lin3e221_loop
 lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e227_place lin3e227_relay lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e221_place lin3e93_sweep lin3e20_zone lin3e213_pair lin3e369_relay.
Local Open Scope nat_scope.
Theorem place_word n irr k nn i t l r s m ts Ke out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> enables ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> Forall (le 2) Ke ->
 rs (tl0 (lin3w_episodes.fw Ke ts)) r = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists mid,lin3w_wipe.CHr (ls left (btoks (blocks ka (i+6) d))) Ke ts r -[tm]->+ mid /\
 slot n irr (S k) (S d) (Placed w) l out mid.
Proof.
 intros ka b j d I L J F Y A T C V0 OK Side left w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (E1:i4K ka b=i+6) by (unfold i4K,b,pairBase;lia).
 assert (E2:i6K ka b=j) by (unfold i6K,b,pairBase,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) d).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=d) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,pairBase;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (i+6) by (unfold i6K,b,pairBase;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (N:=cntA (S n) irr) in *.
 assert (M:enables ka (i6K ka b) d) by (rewrite E2;exact T).
 destruct (place_hidden ka nn b d _ (restAt ka irr N (S k) l) out _ ts r K F ltac:(lia) E3 M U OK V0 Side)
    as (V & mid & Q & State).
 rewrite E1 in Q. rewrite E2 in V,State.
 assert (I0:i0K ka+2<=firstIndex irr k) by lia.
 assert (J0:2*S k<=N) by (unfold fourMore in J;lia).
 pose proof (pack n irr k _ _ l _ _ I0 J0 State) as Inv.
 split;[exact V|]. exists mid. split;[|exact Inv].
 unfold left. fold ka N. rewrite (split_at _ _ _ _ _ I0 J0).
 rewrite lin3d27_death.CHr_ls. exact Q.
Qed.
Theorem lift_word n irr k nn i t l r s m ts Ke out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> Forall (le 2) Ke ->
 rs (tl0 (lin3w_episodes.fw Ke ts)) r = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, lin3w_wipe.CHr (ls left (btoks (blocks ka (i+6) d))) Ke ts r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l out dst.
Proof.
 intros ka b j d I L J F Y A T C V0 OK Side left.
 destruct (place_word n irr k nn i t l r s m ts Ke out I L J F Y A (proj1 (proj1 T)) C V0 OK Side) as (V & mid & Q & Inv).
 fold ka j d left in V,Q,Inv.
 assert (Size:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 assert (E:j=firstIndex irr k) by exact L.
 pose proof T as T0. rewrite E in T0.
 destruct (finish_at n irr k nn d _ l _ mid (upperP ka) ltac:(fold ka;lia) J F Y T0 Size V Inv)
   as (_ & _ & u & x & C' & Run).
 fold ka in C',Run. rewrite <-E in C',Run.
 eexists. split;[exact (progress_trans _ _ _ _ Q Run)|].
 unfold RelayAt. cbv zeta. fold ka j d.
 split;[unfold fourMore,firstIndex in *;lia|]. split;[exact J|].
 split;[unfold relayIndex,fourMore,firstIndex in *;lia|].
 split;[exact A|]. split;[exact T|]. exists s,m,u,x. exact (conj C (conj C' eq_refl)).
Qed.
Theorem place_first n irr k nn i t l r s m ts Bs out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> enables ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r) = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists mid,lin3w_wipe.CHr (ls (ls left (btoks (blocks ka (i+6) d))) (btoks Bs)) [] ts r -[tm]->+ mid /\
 slot n irr (S k) (S d) (Placed w) l out mid.
Proof.
 intros ka b j d I L J F Y A T C V0 GE Gap left w. rewrite lin3d27_death.CHr_ls,app_nil_l.
 apply (place_word n irr k nn i t l r s m ts _ out I L J F Y A T C V0 (btoks_ge2 Bs GE)).
 rewrite (walk_blocks Bs ts r V0 GE). exact Gap.
Qed.
End lin3e787_first.

Module lin3e373_lift.
Import lin3c3_marker lin3d27_death lin3e9_inv lin3e227_relay lin3e223_cycle lin3e223_place lin3e221_loop lin3e137_cnt lin3e369_cycle lin3e369_relay
 lin3e368_origin lin3e221_blocks lin3e223_token lin3e227_place lin3e20_asc lin3e13_turn lin3e20_zone lin3e9_ret lin3e205_turn lin3e115_entry
 lin3e36_resK lin3e36_res lin3e224_rear lin3e213_pair lin3e221_full lin3r_round lin3r_rules lin3e787_first.
Local Open Scope nat_scope.
Theorem lift_saved n irr k nn i t l r s m v Bs out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 3<=v -> ge2 Bs ->
 gapsR Bs ([S0]^^(v-2) *> mk6 *> r) = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, lin3w_wipe.CHr (ls (ls left (btoks (blocks ka (i+6) d))) (btoks Bs)) [2;v] [Tp] r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l out dst.
Proof.
 intros ka b j d I L J F Y A T C V0 GE Gap left. rewrite lin3d27_death.CHr_ls.
 apply (lift_word n irr k nn i t l r s m [Tp] ([2;v]++btoks Bs) out I L J F Y A T C eq_refl).
 - constructor;[lia|]. constructor;[lia|exact (btoks_ge2 Bs GE)].
 - rewrite lin3d38_level0.fw_app,walk_blocks by (exact GE || apply lin3d38_level0.startsPO'_fw;reflexivity).
   rewrite lin3e205_turn.peel by exact V0. exact Gap.
Qed.
End lin3e373_lift.

Module lin3e610_mature.
Import Individual62 lin3r_rules lin3d27_death lin3e115_entry lin3e137_cnt lin3e13_turn lin3e20_asc lin3e20_zone lin3e213_pair lin3e221_blocks
 lin3e221_full lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e227_place lin3e227_relay lin3e368_origin lin3e369_cycle
 lin3e369_relay lin3e36_res lin3e36_resK lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e787_first.
Local Open Scope nat_scope.
Theorem lift_saved_word n irr k nn i t l r s m ts Bs out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r) = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, lin3w_wipe.CHr (ls (ls left (btoks (blocks ka (i+6) d))) (btoks Bs)) [] ts r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l out dst.
Proof.
 intros ka b j d I L J F Y A T C V0 GE Gap left. rewrite lin3d27_death.CHr_ls,app_nil_l.
 apply (lift_word n irr k nn i t l r s m ts _ out I L J F Y A T C V0 (btoks_ge2 Bs GE)).
 rewrite (walk_blocks Bs ts r V0 GE). exact Gap.
Qed.
End lin3e610_mature.
