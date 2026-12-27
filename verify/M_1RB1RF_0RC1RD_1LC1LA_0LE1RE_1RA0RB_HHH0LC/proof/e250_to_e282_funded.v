(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue d0_to_e12_ret d40_to_r20_jumpc e106_to_e194_cut e17_to_f74_low e184_to_e227_upper
 e197_to_e213_contact e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land
 e234_to_h08_back e239_to_e506_start e246_to_h10_exit e249_end_to_fall e27_to_e38_up e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e84_to_zq_form
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e250_token.
Import lin3t_round lin3b1_jump lin3e34_tr lin3e236_deposit lin3e40_l3 lin3e241_size lin3e221_loop lin3e216_room lin3e243_place lin3e245_fire
 lin3e249_fall lin3e249_room lin3e247_train lin3e247_paid lin3e213_contact lin3e249_guard lin3e249_range lin3e249_end lin3r20_round lin3e38_lvk
 lin3e233_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem token5_large q p D B a :
 scales5 q p -> within5 q (value q D) -> Z.of_N a=token5 q p D B ->
 (p4 (p+q)<=Z.of_N (a-2))%Z.
Proof.
 intros H M E.
 pose proof (proj2 (proj2 (train5_bounds _ _ _ H M))) as R.
 set (z:=p+q) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(destruct H as ((P & _) & _);unfold z;lia)) as L.
 rewrite <-p4_eq in L.
 assert (G:(lin3e190_merge.bias [] (final5 z) tE= -4*Z.of_nat (final5 z)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold token5,endV5 in E. fold z in E. rewrite G in E.
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 unfold final5 in E. lia.
Qed.
Lemma deposit5_room n v a :
 let ka:=level n in let f:=size5 (fourthSize ka) (span4 n) in
 (p4 (v+f)<=Z.of_N (a-2))%Z ->
 (B0of (front3 ka) (M3K ka)<=Z.of_N (a-2))%Z.
Proof.
 intros ka f A.
 assert (K:odd4 n<=v+f).
 { pose proof (proj1 (train_scale4 n)). unfold f,size5,z3. lia. }
 pose proof (compare_p4 _ _ K).
 pose proof (front_room n (N.to_nat a) ltac:(lia)) as E.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N in E by lia. exact E.
Qed.
End lin3e250_token.

Module lin3e250_walk.
Import lin3r_round lin3b2_rle lin3e9_ret lin3e20_asc lin3e34_tr lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_cross
 lin3e230_loop lin3e221_loop lin3e235_link lin3e236_stack lin3e223_cycle lin3e224_rear lin3e228_loop lin3e38_fin lin3e25_body lin3e249_fall
 lin3m2_ahalf lin3e38_up lin3c9_glue lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma overflow_walk5 l Bs Bs' f a R :
 WOv f *> 0inf=den R 0inf ->
 overflow5 (ls (ls l (btoks Bs)) (btoks Bs')) f a=Walk l (Bs'++Bs) a R.
Proof.
 intro E. unfold overflow5,Walk. rewrite btoks_app,ls_app,E. reflexivity.
Qed.
Lemma suffix5 f : exists R, WOv f *> 0inf=den R 0inf.
Proof. apply Fin_app. unfold Fin. exists (@nil lin3b2_rle.run). reflexivity. Qed.
Lemma return5 n N k i t l st u x Bs a Rt j extra a0 R0 f :
 let ka:=level n in let d:=balanceAt ka i t in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> ge2 extra -> (2<=a0)%N ->
 gapsR extra ([S0]^^(N.to_nat (a0-2)) *> den R0 0inf) =
 [S0]^^(N.to_nat (a-2)) *> den Rt 0inf ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z ->
 WOv f *> 0inf=den R0 0inf ->
 resumed n N k i t l Rt st a
   (overflow5 (ls (ls (relayLeft ka N k i t l) (btoks Bs)) (btoks extra)) f a0).
Proof.
 intros ka d I E J W A F C L B GE S0a EQ Y R.
 rewrite (overflow_walk5 _ _ _ _ _ R0 R).
 exact (stacked_loop n N k i t l st u x Bs a Rt j extra a0 R0 I E J W A F C L B GE S0a EQ Y).
Qed.
End lin3e250_walk.

Module lin3e280_walk.
Import lin3e247_paid lin3e249_room lin3e249_fall lin3e258_forecast lin3e41_tow lin3r_round lin3b2_rle lin3m2_ahalf lin3e257_budget lin3e20_asc
 lin3e9_inv lin3e279_rows lin3e250_walk lin3e20_zone lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap.
Definition residue ds p v R :=
 WOv (final5 (v+size5 (child_size ds) p)) *> 0inf=den R 0inf.
Definition walk_back ds ss r s m l p v dst :=
 exists a R Bs,
 let B:=rebuild ds ss r a R in
 residue ds p v R /\ (2<=a)%N /\ ge2 Bs /\ dst=Walk l Bs a R /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s m-2)) *> den B 0inf.
Local Opaque lin3e230_cost.thirdGap forecast coin restored bigToken.
Theorem unwind ds ss r s n l p b v dst :
 sent_rows ds ss r s n l p b v dst ->
 walk_back ds ss r s n l p v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & _ & _ & W & Z & w & X0 & _ & _ & _ & _ & a & A & _ & Eq).
   destruct (suffix5 (final5 (v+size5 (S (Pnx (dP d))) p))) as (R & L).
   exists a,R,Bs. split;[exact L|]. split;[exact A|]. split;[exact Y|]. split.
   + rewrite Eq. unfold overflow5,Walk. rewrite L. reflexivity.
   + exact (restore_row _ _ _ _ _ _ a R X).
 - destruct z as [|z zs];[contradiction|].
   set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)) in *.
   destruct (IH (z::zs) r' u m (ls l (btoks Bs)) T)
     as (a & R & Us & L & A & Ge & Eq & Gap).
   exists a,R,(Us++Bs). split;[exact L|]. split;[exact A|]. split.
   + apply Forall_app. exact (conj Ge Y).
   + split.
     * rewrite Eq. unfold Walk. rewrite btoks_app,ls_app. reflexivity.
     * rewrite lin3e9_ret.gapsR_app,Gap.
       rewrite (child_coin d r rs G g gf u m M).
       exact (restore_row _ _ _ _ _ _ (coin d r row)
         (rebuild (e::t) (z::zs) r' a R) X).
Qed.
End lin3e280_walk.

Module lin3e282_price.
Import lin3e233_middle lin3e213_contact lin3e247_paid lin3e249_guard lin3e249_room lin3e249_fall lin3e247_value lin3e41_tow lin3e279_suffix
 lin3e230_cost Individual62 ES_v3 lin3r_round lin3b2_rle List Arith Lia NArith ZArith Bool lin3e20_asc lin3e9_inv lin3e279_rows lin3e250_token
 lin3m2_ahalf lin3e93_sweep ListNotations.
Local Open Scope nat_scope.
Lemma frozen_prefix f i j :
 [S0]^^i *> WOv f *> 0inf=[S0]^^j *> WOv f *> 0inf -> i=j.
Proof.
 revert j. induction i as [|i IH];intros [|j] H.
 - reflexivity.
 - discriminate H.
 - discriminate H.
 - injection H as T. f_equal. exact (IH j T).
Qed.
Lemma walk_unique l l' xs a a' R f :
 WOv f *> 0inf=den R 0inf ->
 overflow5 l f a=Walk l' xs a' R -> a=a'.
Proof.
 intros E H. unfold overflow5,Walk in H. rewrite <-E in H.
 injection H as H1 H2. apply N2Nat.inj.
 exact (frozen_prefix f _ _ H2).
Qed.
Local Opaque lin3e34_tr.B0of lin3e9_unit.KR thirdGap lin3e258_forecast.forecast token5 final5 overflow5 size5.
Theorem sent_price ds ss r s m l p b v dst :
 let q:=child_size ds in let f:=size5 q p in
 train_room q p b v -> sent_rows ds ss r s m l p b v dst ->
 exists L a, dst=overflow5 L (final5 (v+f)) a /\ (p4 (v+f)<=Z.of_N (a-2))%Z.
Proof.
 revert ss r s m l. induction ds as [|d t IH];intros ss r s m l q f H T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & n & _ & _ & _ & T).
 destruct t as [|e t].
 - destruct T as (_ & _ & M & W & Z & w & X & _ & _ & _ & _ & a & _ & U & E).
   exists (ls l (btoks Bs)),a. split;[exact E|].
   destruct H as (D & H & _ & B). set (I:=atOdd q u (Z.to_N (thirdGap (dP d) gf))) in *.
   assert (J:within5 f (value f (debt5 q p I b))).
   { unfold value,debt5. fold f. rewrite Z.sub_add. exact (signal_band q p I b D M B). }
   exact (token5_large f v _ _ a H J U).
 - exact (IH _ _ _ _ _ H T).
Qed.
End lin3e282_price.

Module lin3e282_funded.
Import lin3e247_paid lin3e258_forecast lin3e41_tow lin3e279_suffix lin3e38_up lin3e227_relay lin3e257_budget lin3e20_asc lin3e224_rear lin3e230_loop
 lin3e9_inv lin3e279_rows lin3e228_loop lin3e273_local lin3e255_tick lin3e236_stack lin3e235_link lin3e230_cross lin3e229_facts lin3e228_free
 lin3e20_zone lin3e34_tr lin3c9_glue lin3e223_place lin3e280_gap lin3e280_walk lin3e36_res lin3e223_cycle lin3e257_measured lin3e221_loop
 lin3e282_price lin3e281_clear lin3e93_sweep.
Local Opaque lin3e27_geo.vL lin3e38_k2.kap2K lin3e27_geo.lam2 lin3e27_geo.muL coin lin3e276_trail.left_labels lin3e230_cost.thirdGap forecast rebuild
 lin3e9_unit.KR balanceAt.
Theorem funded_restart n N k i t l w f ds rs G g gf z rows p b v c j :
 let ka:=level n in let d:=lowD ka w in let r:=balanceAt ka i t in
 let st:lst:=(rs,G,Some g,Some gf) in
 train_room (child_size (f::ds)) p b v ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> payable d r (brief st) ->
 (exists s m, carryData ka (nextEight i) (twoExtra t) s m /\
    sent_rows (d::f::ds) (st::z::rows) r s m (relayLeft ka N k i t l) p b v c) ->
 exists a R,
 residue (f::ds) p v R /\ (2<=a)%N /\
 (p4 (v+size5 (child_size (f::ds)) p)<=Z.of_N (a-2))%Z /\
 resumed n N k i t l (rebuild (f::ds) (z::rows) (forecast d r (brief st)) a R)
    st (coin d r st) c.
Proof.
 intros ka d r st Tr I0 J L W H F (s & m & C & Bs & u & x & X & Y & M & T).
 assert (D:LvD d) by (apply root_ok;unfold ka,level;lia).
 destruct (paid_room d r rs G g gf D (proj1 H) (proj2 H) F) as (Room & _ & _ & _ & Cap).
 assert (Fit:fits ka r st) by (unfold fits,capSb;apply Z.leb_le;exact Room).
 set (r':=forecast d r (brief st)) in *.
 destruct (unwind (f::ds) (z::rows) r' u x _ p b v c T) as (a & R & Us & S0 & A & Ge & Eq & Gap).
 assert (E:bigToken u x=coin d r st) by exact (child_coin d r rs G g gf u x M).
 destruct (sent_price (f::ds) (z::rows) r' u x _ p b v c Tr T) as (rear & a0 & O & Price).
 pose proof (walk_unique _ _ _ _ _ _ _ S0 (eq_trans (eq_sym O) Eq)) as Same.
 subst a0. rewrite E in Gap. exists a,R. split;[exact S0|]. split;[exact A|]. split;[exact Price|]. rewrite Eq.
 assert (Z0:labelsU ka r rs s m Bs) by exact X.
 pose proof (stacked_loop n N k i t l st s m Bs (coin d r st) _ j Us a R
   I0 J L W H Fit C Z0 Y Ge A Gap Cap) as Return.
 unfold Walk in Return |- *. rewrite btoks_app,ls_app in Return. exact Return.
Qed.
Lemma installed_zone d ds ss R :
 TowD (d::ds) ->
 install (d::ds) ss R=runsZ (dP d) (zoneT (d::ds) ss []) R.
Proof.
 revert d ss. induction ds as [|e ds IH];intros d [|s t] D;try reflexivity.
 - destruct s as [[[xs G] g] gf].
       change (runsZ (dP d) [lvOf (dP d) (xs,G,g,gf)] (install (e::ds) t R)=
        runsZ (dP d) [lvOf (dP d) (xs,G,g,gf)] (runsZ (Pnx (dP d)) (zoneT (e::ds) t []) R)).
   rewrite (IH e t (proj2 (proj2 D))), (proj1 (proj1 (proj2 D))). reflexivity.
Qed.
End lin3e282_funded.
