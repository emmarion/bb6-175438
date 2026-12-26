From L3 Require lin3e15_inst lin3e20_zone lin3e223_place lin3e238_range lin3e27_geo lin3e302_pure lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_lvg lin3e40_reg lin3e41_fin lin3e481_width lin3e493_match lin3e503_direct lin3e504_age lin3e504_hist lin3e508_dist lin3e508_size lin3e510_size lin3e511_price lin3e511_scale lin3e514_deficit lin3e516_checkwin lin3e516_credit lin3e516_digit lin3e516_merge lin3e516_origin lin3e516_unit lin3e516_value lin3e522_exact lin3e522_origin lin3e522_tests lin3e522_turn lin3e522_width lin3e554_factor lin3e554_guard lin3e555_age lin3e596_base lin3e596_digit lin3e596_variation lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv lin3h15_e504_hist lin3h17_limit lin3h22_values lin3h32_line lin3h32_rows lin3k_phi lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e302_pure lin3e9_inv lin3e504_hist lin3e35_kap lin3e38_lvl lin3e223_place lin3e92_crossz lin3e83_law lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e551_call.onCall.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e522_exact lin3e503_direct lin3e15_inst lin3e238_range lin3e516_origin lin3e504_hist lin3e554_factor lin3e554_guard lin3e504_age lin3e511_scale lin3e522_origin lin3e522_tests lin3e508_size lin3e510_size lin3e516_value lin3e516_digit lin3e516_credit lin3e522_turn lin3e522_width lin3e508_dist lin3e493_match lin3e35_hcr lin3e481_width lin3e516_checkwin lin3e511_price lin3e516_unit lin3e92_crossz lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e40_reg lin3e516_merge lin3s7_blk lin3e40_lvg lin3e596_variation lin3e596_digit lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts.
Definition strO d j := muL lam3^Z.of_nat j*(boost*(273537564925*muL lam2^Z.of_nat (d-1)*(1479*1021^Z.of_nat (2+2*d)*p4 (23+8*d)))).
Lemma str_scale d j : stretched d j=16336*strO d j.
Proof.
 unfold stretched,bump,weight,factorY,strO.
 replace (2*(10+4*d)+5)%nat with (2+(23+8*d))%nat by lia. rewrite (quad_plus 2). change (p4 2) with 16.
 replace (5+2*d-2)%nat with (S (2+2*d)) by lia. rewrite (Nat2Z.inj_succ (2+2*d)),Z.pow_succ_r by lia. ring.
Qed.
Lemma strO_shape d j : (15|strO d j) /\ (p4 (18+8*d)|strO d j).
Proof.
 destruct (stretched_shape d j) as [A [b B]]. rewrite str_scale in A,B. split.
 - exact (Gauss 15 16336 _ A ltac:(apply Zgcd_1_rel_prime;reflexivity)).
 - apply (Gauss _ 1021).
   + exists b. replace (spanT d) with (2+(18+8*d))%nat in B by (unfold spanT;lia). rewrite quad_plus in B. change (p4 2) with 16 in B. lia.
   + rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma strO_bound d j : 1<=strO d j /\ 65536*strO d j<=p4 (ageWidth d j).
Proof. destruct (stretched_bound d j) as [B U]. rewrite str_scale in B,U. lia. Qed.
Definition smallO d j := 6400+87*strO d j.
Definition highO d j := 32000+30*strO d j.
Lemma room_O d j : (2<=d /\ j<=d)%nat -> 240*Z.of_nat (ageWidth d j)<=p4 (16+8*d).
Proof.
 intros J. pose proof (room_t (16+8*d-1) ltac:(lia)) as H.
 replace (16+8*d)%nat with (S (16+8*d-1)) by lia.
 rewrite quad_step. unfold ageWidth,reach_width,widthR,spanT in *. lia.
Qed.
Theorem amountO ka d j : (2<=d /\ j<=d)%nat -> (6<=ka)%nat -> (16+8*d<=ka)%nat ->
 let h:=ageLength ka d j in
 exists x:N, 15*Z.of_N x=smallO d j+p4 ka*highO d j /\
 4*Z.of_N x+20<p4 h /\ (x mod 1024=768)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=(16+8*d)%nat) in *. set (r:=ageWidth d j).
 assert (T:(20<=t<=ka)%nat) by (unfold t in *;lia).
 destruct (strO_shape d j) as [[a E] [b F]]. replace (18+8*d)%nat with (2+t)%nat in F by (unfold t;lia). rewrite quad_plus in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=2560+6400*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=smallO d j+p4 ka*highO d j).
 { unfold smallO,highO,x. rewrite E. ring_simplify. lia. }
 destruct (strO_bound d j) as [B U]. fold r in U.
 assert (V:6400<=smallO d j /\ 32*smallO d j<=p4 r /\ 32000<=highO d j /\ 32*highO d j<=p4 r).
 { assert (G:2097152<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 11 r ltac:(unfold r,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold smallO,highO. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,ageLength,r;lia).
   clear - A H V M. nia.
 - apply (third_credit _ t ka r (smallO d j));try lia.
   + unfold r,ageWidth,reach_width,widthR,t,spanT. lia.
   + exact (room_O d j J).
   + exists (87*b*p4 2+p4 (ka-t)*highO d j).
     rewrite X,A. unfold smallO. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold smallO in N. rewrite E in N. ring_simplify in N. lia.
   + exists (highO d j). rewrite X. exact A.
Qed.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Lemma massO ka t j : (6<=ka)%nat -> vL lam3 (kap3K ka) (ageValue ka t j)=16336*(cfL lam3 (t+j) j*W2 ka).
Proof.
 intro K. rewrite age_mass. rewrite (lin3e596_base.exact_initial ka K).
 rewrite triple_factor by lia. rewrite <-factor3. unfold anchor. rewrite aged_mass.
 pose proof (due_mass ka 2 0 K) as D. rewrite Nat.add_0_r in D. rewrite D,(lin3h17_limit.seed_scale ka K).
 unfold cfL,W2,lin3h22_values.wt. replace (t+j-j)%nat with t by lia.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite !Z.pow_1_r.
 generalize (factor (upperP ka) lam2),(muL lam3^Z.of_nat j),(lam3^Z.of_nat t),(muL lam2),(lam2^2),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
 clear. intros. ring.
Qed.
Lemma mZ_two h : mZ (h+2)=16*mZ h.
Proof. unfold mZ. replace (Z.of_nat (S (h+2))) with (Z.of_nat (S h)+2) by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16. ring. Qed.
Lemma pairO ka t j h v : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) v=cfL lam3 (t+j) j*W2 ka ->
 exists z, 15*(skew ka-v)=smallO (2+2*t) j+p4 ka*highO (2+2*t) j+z*mZ h.
Proof.
 intros K W M. destruct (regular_pair ka t j (h+2) K W) as (u & z & E & V). cbv zeta in E,V.
 rewrite (massO ka t j K),<-M in V. rewrite mZ_two in E,V.
 assert (S0:muL lam3^Z.of_nat j*variation ka (2+2*t)=16336*((87+30*p4 ka)*strO (2+2*t) j)).
 { transitivity ((87+30*p4 ka)*stretched (2+2*t) j);[unfold variation,stretched;ring|]. rewrite str_scale. ring. }
 rewrite S0 in E,V. set (s:=(87+30*p4 ka)*strO (2+2*t) j) in *.
 assert (R:vL lam3 (kap3K ka) (ageValue ka t j)=16336*vL lam3 (kap3K ka) v) by (rewrite (massO ka t j K),<-M;reflexivity).
 assert (Q:(mZ h | 15*vL lam3 (kap3K ka) v+(lam3-1)*s)).
 { apply (Gauss _ 1021).
   - exists z. apply (Z.mul_reg_l _ _ 16);[lia|]. transitivity (15*(16336*vL lam3 (kap3K ka) v)+(lam3-1)*(16336*s));[ring|]. rewrite V. ring.
   - unfold mZ. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 destruct Q as [q Q].
 assert (D:(mZ h | 15*(skew ka-v)-(floorPart ka+s))).
 { apply (Gauss _ (15*(lam3-1))).
   - exists (15*((lam3-1)*u*16+z*16-q)).
     unfold vL in R,V,Q.
     assert (X:15*((lam3-1)*skew ka+kap3K ka)=(lam3-1)*(floorPart ka+16336*s+u*(16*mZ h))+15*((lam3-1)*ageValue ka t j+kap3K ka))
       by (rewrite <-E;ring).
     rewrite R,V in X.
     transitivity (15*(15*((lam3-1)*skew ka+kap3K ka)-15*((lam3-1)*v+kap3K ka)-(lam3-1)*(floorPart ka+s)));[ring|].
     rewrite X. replace (15*((lam3-1)*v+kap3K ka)) with (q*mZ h-(lam3-1)*s) by lia. ring.
   - unfold mZ. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply rel_prime_sym. exact multiplier_coprime. }
 destruct D as [d D]. exists d. transitivity (floorPart ka+s+d*mZ h);[lia|]. unfold s,floorPart,smallO,highO. ring.
Qed.
Theorem residueO ka t j h x v : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) v=cfL lam3 (t+j) j*W2 ka ->
 15*Z.of_N x=smallO (2+2*t) j+p4 ka*highO (2+2*t) j ->
 v mod mZ h=(-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof.
 intros K W M X. destruct (pairO ka t j h v K W M) as (u & E).
 apply (cancel15 _ _ _ u). fold (skew ka).
 replace (15*(skew ka-Z.of_N x-v)) with (15*(skew ka-v)-15*Z.of_N x) by ring. rewrite E,X. ring.
Qed.
Theorem readyO ka t j v :
 (j<=2+2*t)%nat -> (6<=ka)%nat -> (32+16*t<=ka)%nat ->
 vL lam3 (kap3K ka) v=cfL lam3 (t+j) j*W2 ka ->
 let h:=ageLength ka (2+2*t) j in
 LvG (ucz3 lin3k_phi.pA) (upstairs ka) h (v mod mZ h)
   lam3 (kap3K ka) (lo3K ka) (M3K ka) false h (D03K ka).
Proof.
 intros R K T Mv h. set (d:=(2+2*t)%nat) in *. assert (J:(2<=d /\ j<=d)%nat) by (unfold d;lia).
 assert (D:(16+8*d<=ka)%nat) by (unfold d;lia).
 set (P:=upstairs ka).
 assert (U:(5<=h /\ 2*S (h+2)<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold h,ageLength,ageWidth,reach_width,widthR,spanT,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+6) h ltac:(unfold h,ageLength,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 6) with 4096 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (amountO ka d j J K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (residueO ka t j h x v K ltac:(lia) Mv A).
 refine (lvg_PL (ucz3 lin3k_phi.pA) ka 2 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   lam3 (kap3K ka) false h ltac:(lia) lam3_ge ClsOb_cz3 uD_cz3 _ _).
 - change (PL ka 2) with P. apply (third_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 1024 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (upstairs_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 2) with P. change (12*Z.of_nat P+16) with (D03K ka).
   unfold P. rewrite (upstairs_debit ka h x X). exact (third_merge P h h x ltac:(lia) ltac:(lia) G B F O).
Qed.
Theorem markerO ka u k v :
 (6<=ka)%nat -> (3*k<=2*u+2)%nat -> vL lam3 (kap3K ka) v=cfL lam3 u k*W2 ka -> upperBand ka v ->
 upper_land (upstairs ka) (Z.to_N v) /\ merge_test (upstairs ka) (D03K ka) v.
Proof.
 intros K J Mv B. set (t:=(u-k)%nat). replace u with (t+k)%nat in Mv by (unfold t;lia).
 assert (H:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (le_dec ka (31+16*t)) as [A|A].
 - refine (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ v H (lvg3_K ka ltac:(lia)) B _).
   unfold c3h,c3K.
   apply (proj2 (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
     ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime)).
   destruct (regular_digit ka t k K) as [z Z0]. rewrite (massO ka t k K),<-Mv in Z0.
   unfold mZ. rewrite <-p4_eq. replace (S (ka+7)) with (ka+8)%nat by lia.
   apply (Z.divide_trans _ (p4 (39+16*t))).
   { exists (p4 (31+16*t-ka)). rewrite <-quad_plus. f_equal. lia. }
   apply (Gauss _ 1021).
   + exists (1+2*z). replace (41+16*t)%nat with (2+(39+16*t))%nat in Z0 by lia. rewrite quad_plus in Z0. change (p4 2) with 16 in Z0. lia.
   + rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
 - exact (upper_tests _ (ageLength ka (2+2*t) k) (v mod mZ (ageLength ka (2+2*t) k)) lam3 (kap3K ka) _ _ _ v H
     (readyO ka t k v ltac:(unfold t;lia) K ltac:(lia) Mv) B eq_refl).
Qed.
