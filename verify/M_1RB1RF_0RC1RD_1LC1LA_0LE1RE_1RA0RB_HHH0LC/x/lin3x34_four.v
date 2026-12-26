From L3 Require lin3e15_ucls lin3e20_zone lin3e223_place lin3e229_hit lin3e236_deposit lin3e252_amount lin3e252_range lin3e27_geo lin3e302_pure lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e39_inst lin3e39_link lin3e39_ncfz lin3e40_lvg lin3e40_reg lin3e40_w4 lin3e40_x lin3e41_fin lin3e481_width lin3e493_match lin3e503_direct lin3e507_bill lin3e508_dist lin3e510_size lin3e510_spans lin3e511_price lin3e511_scale lin3e514_deficit lin3e516_credit lin3e516_digit lin3e522_origin lin3e522_turn lin3e522_width lin3e531_accept lin3e538_credit lin3e538_merge lin3e538_size lin3e538_tests lin3e538_unit lin3e538_value lin3e555_age lin3e567_class lin3e567_pair lin3e567_size lin3e575_fit lin3e575_gate lin3e575_prices lin3e575_scale lin3e575_words lin3e596_digit lin3e597_fixed lin3e597_res lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv lin3h32_band lin3h32_line lin3h32_rows lin3s7_blk lin3x17_mark.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3s7_blk lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
From L3 Require Import lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge hitY.
From L3 Require Import lin3e531_accept lin3e555_age.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e252_amount lin3e252_range lin3e236_deposit lin3e538_size lin3e39_inst lin3e39_link lin3e41_fin lin3e40_w4 lin3e516_digit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e567_pair lin3e567_class lin3e538_credit lin3e567_size lin3e39_ncfz lin3e40_x lin3e538_unit lin3e538_merge lin3e538_value lin3e538_tests lin3e40_lvg lin3e40_reg lin3e38_lvl lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_words lin3e93_sweep.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e575_gate.
Local Open Scope Z_scope.
Local Notation strO := lin3x17_mark.strO.
Local Notation cfL := lin3h32_line.cfL.
Local Notation W2 := lin3h32_rows.W2.
Local Notation factor := lin3e302_pure.factor.
Definition walkO d b j := muL (lamT 2)^Z.of_nat j*(multiplier*strO d b).
Definition spanO d := (14+8*d)%nat.
Lemma walk_scaleO d b j : walkScale d b j=16336*walkO d b j.
Proof. unfold walkScale,scaled4,walkO. rewrite lin3x17_mark.str_scale. ring. Qed.
Lemma walk_sizeO d b j : 1<=walkO d b j /\ 65536*walkO d b j<=p4 (walkWidth d b j).
Proof. destruct (walk_size d b j) as [A B]. rewrite walk_scaleO in A,B. lia. Qed.
Lemma walk_shapeO d b j : (15|walkO d b j) /\ (p4 (spanO d)|walkO d b j).
Proof.
 destruct (walk_shape d b j) as [A [v B]]. rewrite walk_scaleO in A,B. split.
 - exact (Gauss 15 16336 _ A ltac:(apply Zgcd_1_rel_prime;reflexivity)).
 - apply (Gauss _ 1021).
   + exists v. replace (localSpan d) with (2+spanO d)%nat in B by (unfold localSpan,spanO;lia). rewrite quad_plus in B. change (p4 2) with 16 in B. lia.
   + rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma walk_roomO d b j : (8<=d /\ b<=d /\ j<=d)%nat -> 240*Z.of_nat (walkWidth d b j)<=p4 (spanO d).
Proof.
 intro B. set (t:=spanO d). pose proof (room_t (t-6) ltac:(unfold t,spanO;lia)).
 replace t with (S (S (S (S (S (S (t-6))))))) at 1 by (unfold t,spanO;lia).
 rewrite !quad_step. unfold walkWidth,width4,ageWidth,reach_width,widthR,t,spanT,spanO in *. lia.
Qed.
Definition lowO d b j := 64600+87*walkO d b j.
Definition highO d b j := 320000+30*walkO d b j.
Theorem amount_four ka d b0 j : (8<=d /\ b0<=d /\ j<=d)%nat -> (6<=ka)%nat -> (spanO d<=ka)%nat ->
 let h:=(ka+walkWidth d b0 j-1)%nat in
 exists x:N, 15*Z.of_N x=lowO d b0 j+p4 ka*highO d b0 j /\
 4*Z.of_N x+20<p4 h /\ (x mod 16=8)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=spanO d). set (r:=walkWidth d b0 j).
 assert (T:(20<=t<=ka)%nat) by (unfold t,spanO in *;lia).
 destruct (walk_shapeO d b0 j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=25640+64000*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=lowO d b0 j+p4 ka*highO d b0 j).
 { unfold lowO,highO,x. rewrite E. ring_simplify. lia. }
 destruct (walk_sizeO d b0 j) as [B U]. fold r in U.
 assert (V:64600<=lowO d b0 j /\ 32*lowO d b0 j<=p4 r /\ 320000<=highO d b0 j /\ 32*highO d b0 j<=p4 r).
 { assert (G:33554432<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 13 r ltac:(unfold r,walkWidth,width4,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold lowO,highO. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r,walkWidth,width4;lia).
   clear - A H V M. nia.
 - apply (next_credit _ t ka r (lowO d b0 j));try lia.
   + unfold r,walkWidth,width4,ageWidth,reach_width,widthR,t,spanT,spanO. lia.
   + exact (walk_roomO d b0 j J).
   + exists (87*b+p4 (ka-t)*highO d b0 j).
     rewrite X,A. unfold lowO. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold lowO in N. rewrite E in N. ring_simplify in N. lia.
   + exists (highO d b0 j). rewrite X. exact A.
Qed.
Definition massF ka a b j := muL (lamT 2)^Z.of_nat j*(factor (upstairs ka) lam3*(cfL lam3 (a+b) b*W2 ka)).
Lemma mass_four ka a b j : (6<=ka)%nat -> vL (lamT 2) (kapT ka 2) (diagonalAge ka a b j)=16336*massF ka a b j.
Proof.
 intro K. unfold massF. induction j as [|j IH].
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   change (diagonalAge ka a b 0) with (budget4 ka (lin3e555_age.ageValue ka a b)).
   rewrite (fourth_factor ka _ ltac:(lia)),(lin3x17_mark.massO ka a b K). change (front3 ka) with (upstairs ka).
   rewrite (lin3h32_band.factor4L (upstairs ka)). change (Z.of_nat 0) with 0. ring.
 - change (diagonalAge ka a b (S j)) with (reG (lamT 2) (kapT ka 2) (diagonalAge ka a b j)). rewrite vL_reG,IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Local Transparent stretched.
Theorem pair_four ka a b j h v : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 exists z, 15*(baseShift ka-v)=lowO (2+2*a) b j+p4 ka*highO (2+2*a) b j+z*mZ h.
Proof.
 intros K W M. destruct (lin3e597_res.lift_regular ka a b j (h+2) K W) as (u & z & E & R). cbv zeta in E,R.
 rewrite (mass_four ka a b j K),<-M in R. rewrite lin3x17_mark.mZ_two in E,R.
 assert (S0:muL (lamT 2)^Z.of_nat j*tilt ka a b=16336*((87+30*p4 ka)*walkO (2+2*a) b j)).
 { transitivity ((87+30*p4 ka)*walkScale (2+2*a) b j);[unfold tilt,variation,walkScale,scaled4,stretched;ring|]. rewrite walk_scaleO. ring. }
 rewrite S0 in E,R. set (s:=(87+30*p4 ka)*walkO (2+2*a) b j) in *.
 assert (T:vL (lamT 2) (kapT ka 2) (diagonalAge ka a b j)=16336*vL (lamT 2) (kapT ka 2) v) by (rewrite (mass_four ka a b j K),<-M;reflexivity).
 assert (Q:(mZ h | 15*vL (lamT 2) (kapT ka 2) v+(lamT 2-1)*s)).
 { apply (Gauss _ 1021).
   - exists z. apply (Z.mul_reg_l _ _ 16);[lia|]. transitivity (15*(16336*vL (lamT 2) (kapT ka 2) v)+(lamT 2-1)*(16336*s));[ring|]. rewrite R. ring.
   - unfold mZ. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 destruct Q as [q Q].
 assert (D:(mZ h | 15*(baseShift ka-v)-(slopeBase ka+s))).
 { apply (Gauss _ (15*(lamT 2-1))).
   - exists (15*((lamT 2-1)*u*16+z*16-q)).
     unfold vL in T,R,Q.
     assert (X:15*((lamT 2-1)*baseShift ka+kapT ka 2)=(lamT 2-1)*(slopeBase ka+16336*s+u*(16*mZ h))+15*((lamT 2-1)*diagonalAge ka a b j+kapT ka 2))
       by (rewrite <-E;ring).
     rewrite T,R in X.
     transitivity (15*(15*((lamT 2-1)*baseShift ka+kapT ka 2)-15*((lamT 2-1)*v+kapT ka 2)-(lamT 2-1)*(slopeBase ka+s)));[ring|].
     rewrite X. replace (15*((lamT 2-1)*v+kapT ka 2)) with (q*mZ h-(lamT 2-1)*s) by lia. ring.
   - unfold mZ. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply rel_prime_sym. exact fourth_prime. }
 destruct D as [d D]. exists d. transitivity (slopeBase ka+s+d*mZ h);[lia|]. unfold s,slopeBase,floorPart,lowO,highO. ring.
Qed.
Theorem residue_four ka a b j h x v : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 15*Z.of_N x=lowO (2+2*a) b j+p4 ka*highO (2+2*a) b j ->
 v mod mZ h=(baseShift ka-Z.of_N x) mod mZ h.
Proof.
 intros K W M X. destruct (pair_four ka a b j h v K W M) as (u & E).
 apply (cancel15 _ _ _ u).
 replace (15*(baseShift ka-Z.of_N x-v)) with (15*(baseShift ka-v)-15*Z.of_N x) by ring. rewrite E,X. ring.
Qed.
Lemma scale_room ka : (18<=ka)%nat -> 2000*Z.of_nat ka<=lin3e83_law.pK ka.
Proof.
 intro K. pose proof (room_t ka K) as R. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L. rewrite pK_l. unfold widthR in R. lia.
Qed.
Theorem ready_four ka a b j v :
 let d:=(2+2*a)%nat in
 (8<=d /\ b<=d /\ j<=d)%nat -> (6<=ka)%nat -> (spanO d<=ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 let h:=(ka+walkWidth d b j-1)%nat in
 LvG ucb3 (Pnx (upstairs ka)) h (v mod mZ h)
  (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka).
Proof.
 intros d R K D Mv h. set (P:=Pnx (upstairs ka)).
 assert (U:(5<=h /\ 2*S (h+2)<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (scale_room ka ltac:(unfold spanO in K,D;lia)). unfold h,walkWidth,width4,ageWidth,reach_width,widthR,spanT,spanO,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+8) h ltac:(unfold h,walkWidth,width4,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 8) with 65536 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (amount_four ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (residue_four ka a b j h x v K ltac:(lia) Mv A). unfold baseShift.
 destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 refine (lvg_PL ucb3 ka 3 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   (lamT 2) (kapT ka 2) false h ltac:(lia) (lamT_ge 2) HC HD _ _).
 - change (PL ka 3) with P. apply (next_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 16 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (top_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 3) with P. change (12*Z.of_nat P+16) with (D04K ka).
   unfold P. rewrite (top_debit ka h x X). exact (next_merge P h h x ltac:(lia) ltac:(lia) G B F O).
Qed.
Lemma digit_four ka a b j : (6<=ka)%nat -> (p4 (39+16*a) | 15*massF ka a b j).
Proof.
 intro K. destruct (lin3e596_digit.regular_digit ka a b K) as [z Z0]. rewrite (lin3x17_mark.massO ka a b K) in Z0.
 assert (D:(p4 (39+16*a) | 15*(cfL lam3 (a+b) b*W2 ka))).
 { apply (Gauss _ 1021).
   - exists (1+2*z). replace (41+16*a)%nat with (2+(39+16*a))%nat in Z0 by lia. rewrite quad_plus in Z0. change (p4 2) with 16 in Z0. lia.
   - rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 unfold massF. destruct D as [q Q]. exists (muL (lamT 2)^Z.of_nat j*factor (upstairs ka) lam3*q).
 transitivity (muL (lamT 2)^Z.of_nat j*factor (upstairs ka) lam3*(15*(cfL lam3 (a+b) b*W2 ka)));[ring|]. rewrite Q. ring.
Qed.
Theorem marker_four ka a b j v :
 let d:=(2+2*a)%nat in (6<=ka)%nat -> (8<=d /\ b<=d /\ j<=d)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j -> lo4K ka<=v<=M4K ka ->
 lin3e15_ucls.LandG ucb3 (Pnx (upstairs ka)) (Z.to_N v) /\ lin3e503_direct.merge_test (Pnx (upstairs ka)) (D04K ka) v.
Proof.
 intros d K J M B. set (P:=Pnx (upstairs ka)). assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 assert (Fin:forall h c, LvG ucb3 P h c (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka) -> v mod mZ h=c ->
   lin3e15_ucls.LandG ucb3 P (Z.to_N v) /\ lin3e503_direct.merge_test P (D04K ka) v).
 { intros h c L R. pose proof (next_tests _ _ _ _ _ _ _ _ v H L B R) as [_ MT]. split;[|exact MT].
   destruct L as (_ & _ & _ & _ & Land & _). exact (Land _ R B). }
 destruct (le_dec (ka+10) (39+16*a)) as [L|L].
 - refine (Fin (ka+9)%nat (c4h ka) (lvg4_K ka ltac:(lia)) _).
   rewrite c4h_eq. apply (proj2 (class_divides _ _ _ _ _ (res_tower ka (ka+9) 2 ltac:(lia) (Hj9 ka ltac:(lia))) fourth_prime)).
   rewrite M. unfold mZ. rewrite <-p4_eq. replace (S (ka+9)) with (ka+10)%nat by lia.
   apply (Z.divide_trans _ (p4 (39+16*a)));[|exact (digit_four ka a b j K)].
   exists (p4 (39+16*a-(ka+10))). rewrite <-quad_plus. f_equal. lia.
 - exact (Fin _ _ (ready_four ka a b j v J K ltac:(unfold spanO,d;lia) M) eq_refl).
Qed.
Definition crossO4 d b j := walkO d b j+4*walkO (d+4) (b+2) j.
Lemma cross_shapeO d b j : (15|crossO4 d b j) /\ (p4 (spanO d)|crossO4 d b j).
Proof.
 destruct (walk_shapeO d b j) as [A B]. destruct (walk_shapeO (d+4) (b+2) j) as [C D].
 unfold crossO4. split;apply Z.divide_add_r;try assumption;apply Z.divide_mul_r;try assumption.
 eapply Z.divide_trans;[|exact D]. unfold spanO.
 replace (14+8*(d+4))%nat with (14+8*d+32)%nat by lia.
 rewrite (quad_plus _ 32). apply Z.divide_factor_l.
Qed.
Lemma cross_sizeO d b j :
 1<=crossO4 d b j /\ 32*(323285+87*crossO4 d b j)<=p4 (span4 d b j) /\ 32*(1600000+30*crossO4 d b j)<=p4 (span4 d b j).
Proof.
 destruct (walk_sizeO d b j) as [L U]. destruct (walk_sizeO (d+4) (b+2) j) as [A B].
 pose proof (quad_le (walkWidth d b j) (walkWidth (d+4) (b+2) j)
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,spanT;lia)) as C.
 pose proof (quad_le 12 (walkWidth (d+4) (b+2) j) ltac:(unfold walkWidth,width4;lia)) as E.
 change (p4 12) with 16777216 in E.
 unfold crossO4,span4. rewrite quad_plus. change (p4 4) with 256. lia.
Qed.
Lemma fit_crossO k d b j : (60<=k -> 8<=d -> b<=d -> j<=d -> spanO d<k+15 -> frozenFit k (spanO d-14) (span4 d b j) (crossO4 d b j))%nat.
Proof.
 intros K D B J T. pose proof (cross_sizeO d b j) as (L & A & C).
 destruct (cross_shapeO d b j) as [M [v V]].
 set (t:=(spanO d-14)%nat).
 assert (Ea:t=(8*d)%nat) by (unfold t,spanO;lia).
 split.
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,spanT,spanO in *;lia.
 - split.
   + pose proof (room_t (t-6) ltac:(lia)).
     replace t with (S (S (S (S (S (S (t-6))))))) at 1 by lia. rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,spanT in *;lia.
   + split;[exact M|]. split;[|lia].
     exists (v*p4 14). rewrite V.
     replace (spanO d) with (t+14)%nat at 1 by (unfold t,spanO;lia).
     rewrite quad_plus. ring.
Qed.
Lemma cross_four k a b j x h v0 v1 w y : (6<=k)%nat -> (2*S (h+2)<=P0K k)%nat ->
 vL (lamT 2) (kapT k 2) v0=massF k a b j -> vL (lamT 2) (kapT k 2) v1=massF k (a+2) (b+2) j ->
 (exists z,crossO4 (2+2*a) b j=w+z*mZ h) ->
 15*y=(323285+87*w)+p4 k*(1600000+30*w) ->
 hitY (Pnx (upstairs k)) v0 v1 x mod mZ h=y mod mZ h.
Proof.
 intros K W M0 M1 [z B] Y.
 destruct (pair_four k a b j h v0 K W M0) as [u E].
 destruct (pair_four k (a+2) (b+2) j h v1 K W M1) as [v F].
 replace (2+2*(a+2))%nat with (2+2*a+4)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 k))).
 unfold crossO4 in B. unfold lowO,highO,baseShift,mZ in *.
 ring_simplify in E. ring_simplify in F.
 assert (A:87*walkO (2+2*a) b j+348*walkO (2+2*a+4) (b+2) j+
    30*p4 k*walkO (2+2*a) b j+120*p4 k*walkO (2+2*a+4) (b+2) j=
    (87+30*p4 k)*(w+z*4^Z.of_nat (S h))).
 { rewrite <-B. ring. }
 ring_simplify in A. ring_simplify in Y. ring_simplify. lia.
Qed.
Theorem frozen_four k a b j v0 v1 x :
 (7<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ j<=2+2*a)%nat ->
 vL (lamT 2) (kapT k 2) v0=massF k a b j -> vL (lamT 2) (kapT k 2) v1=massF k (a+2) (b+2) j ->
 let Y:=hitY (Pnx (upstairs k)) v0 v1 x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J M0 M1 Y X. set (d:=(2+2*a)%nat) in *.
 destruct (le_dec (k+15) (spanO d)) as [T|T].
 - set (h:=(k+15-1)%nat). exists h.
   pose proof (lK_Z k ltac:(lia)) as B. rewrite <-p4_eq in B.
   pose proof (lin3e510_spans.scale_bound k ltac:(lia)) as I.
   pose proof (upper_level k ltac:(lia)) as P.
   pose proof (quad_pos k) as Q.
   assert (Space:(4<=h /\ 2*S (h+2)<=P0K k /\ 2*h+h+2<=size4 k /\ S h<=Pnx (upstairs k))%nat).
   { unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia. }
   destruct Space as (L & U & V & _).
   assert (G:8*Z.of_nat (size4 k)+7<=p4 h).
   { unfold h. replace (k+15-1)%nat with (k+14)%nat by lia.
     rewrite quad_plus. change (p4 14) with 268435456. unfold size4,upstairs,Pnx. lia. }
   set (y:=(128219+320000*lK k)%N).
   assert (E:15*Z.of_N y=323285+p4 k*1600000).
   { unfold y. rewrite N2Z.inj_add,N2Z.inj_mul. lia. }
   assert (A:4*Z.of_nat (size4 k)+7<=Z.of_N y) by (unfold size4,upstairs,Pnx;lia).
   assert (M:(8*y<4^N.of_nat (S h))%N).
   { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
     replace (S h) with (k+15)%nat by (unfold h;lia). rewrite quad_plus. change (p4 15) with 1073741824. lia. }
   assert (Z0:exists z,crossO4 d b j=0+z*mZ h).
   { destruct (proj2 (cross_shapeO d b j)) as [v W].
     replace (spanO d) with ((k+15)+(spanO d-(k+15)))%nat in W by lia.
     rewrite quad_plus in W. exists (v*p4 (spanO d-(k+15))).
     unfold mZ. replace (S h) with (k+15)%nat by (unfold h;lia). rewrite <-p4_eq,W. ring. }
   pose proof (mod_price _ _ _ X (cross_four k a b j x h v0 v1 0 _ ltac:(lia) U M0 M1 Z0 E) ltac:(lia)) as R.
   destruct (lin3e597_fixed.regular_frozen_words k y K E M) as (W & S0 & T0 & F & C).
   rewrite R.
   refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T0 F C).
   + clear - V. lia.
   + clear - V. lia.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
 - assert (K6:(60<=k)%nat) by (unfold spanO in T;lia).
   set (t:=(spanO d-14)%nat). set (r:=span4 d b j). set (w:=crossO4 d b j).
   assert (B:frozenFit k t r w) by (apply fit_crossO;lia).
   assert (Rr:(r<=100*k)%nat) by (destruct B as ((_ & _ & B) & _);exact B).
   set (h:=(k+r-1)%nat). exists h.
   destruct (frozen_space k t r w K6 B) as ((L & U & V & _) & G). fold h in L,U,V,G.
   assert (U2:(2*S (h+2)<=P0K k)%nat).
   { pose proof (scale_room k ltac:(lia)). unfold h,lin3e83_law.pK in *. lia. }
   destruct (amount4_fit k t r w K6 B) as (y & E & A & D).
   assert (M:(8*y<4^N.of_nat (S h))%N).
   { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
     replace (S h) with (k+r)%nat by (unfold h;lia). exact D. }
   pose proof (mod_price _ _ _ X (cross_four k a b j x h v0 v1 w _ ltac:(lia) U2 M0 M1 ltac:(exists 0;unfold w,d;ring) E) ltac:(lia)) as R.
   destruct (frozen_words k t r w y B E M) as (W & S0 & T0 & F & C).
   rewrite R.
   refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T0 F C).
   + clear - V. lia.
   + clear - V. lia.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
