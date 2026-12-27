(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c1_to_z09_cross e110_to_h08_path e17_to_f74_low e184_to_e227_upper e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e267_to_e581_range e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge
 e290_to_e549_weight e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e38_to_e772_index e39_to_e523_paid e39_to_w08_pow e409_to_h50_bridge
 e424_to_e581_prices e481_to_e597_fixed e482_to_e492_test e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e505_to_e537_single
 e516_credit_to_credit e516_to_e715_compare e522_to_e566_weight e522_to_e567_amount e534_to_e575_words e534_to_e596_child e537_to_e575_mod
 e544_to_h24_row e547_to_h17_limit e554_to_e596_marker e554_to_e596_variation e575_gate_to_gate e83_to_e89_tokj e92_to_e509_factor h20_to_h30_restart.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h32_rows.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3h30_ladder lin3e39_inst lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values
 lin3e41_fin lin3e302_pure lin3h32_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Definition W2 ka : Z := factor (upperP ka) lam2*(wt 0*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma cf_coef u k : (k<=u)%nat -> coefAt u k=cfL lam3 u k*wt 0.
Proof.
 intro H. unfold coefAt,cfL. replace (wt (u-k)) with (wt (0+(u-k))) by (f_equal;lia). rewrite wt_add. ring.
Qed.
Lemma mass_bridge ka c v : massG (d3K ka 17 17 0) (W2 ka) c v <-> mass ka (c*wt 0) v.
Proof.
 unfold massG,massAt,W2. cbn [dlam dkap d3K]. rewrite <-lam3_T,<-(kap3K_T ka).
 generalize (vL lam3 (kap3K ka) v),(factor (upperP ka) lam2),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)),(wt 0).
 intros V F S0 w. replace (F*(c*w*S0)) with (c*(F*(w*S0))) by ring. tauto.
Qed.
End lin3h32_rows.

Module lin3x17_mark.
Import lin3k_phi lin3e27_geo lin3e38_k2 lin3e39_inst lin3e302_pure lin3e35_kap lin3e38_lvl lin3e223_place lin3e83_law lin3e20_zone lin3e40_l3
 lin3e41_fin lin3e514_deficit lin3e522_exact lin3e503_direct lin3e15_inst lin3e238_range lin3e516_origin lin3e504_hist lin3e554_factor lin3e554_guard
 lin3e504_age lin3e511_scale lin3e522_origin lin3e522_tests lin3e508_size lin3e510_size lin3e516_value lin3e516_digit lin3e516_credit lin3e522_turn
 lin3e522_width lin3e508_dist lin3e493_match lin3e35_hcr lin3e481_width lin3e516_checkwin lin3e511_price lin3e516_unit lin3e92_crossz lin3e9_inv
 lin3e555_age lin3e40_reg lin3e516_merge lin3s7_blk lin3e40_lvg lin3e596_variation lin3e596_digit lin3e93_sweep Znumtheory Zpow_facts.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e551_call.onCall lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Definition strO d j := muL lam3^Z.of_nat j*(boost*(273537564925*muL lam2^Z.of_nat (d-1)*(1479*1021^Z.of_nat (2+2*d)*p4 (23+8*d)))).
Lemma str_scale d j : stretched d j=16336*strO d j.
Proof.
 unfold stretched,bump,lin3h16_e511_scale.weight,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,factorY,strO. rewrite !Nat.sub_0_r.
 replace (2*(10+4*d)+5)%nat with (2+(23+8*d))%nat by lia. rewrite (quad_plus 2). change (p4 2) with 16.
 replace (5+2*d-2)%nat with (S (2+2*d)) by lia. rewrite (Nat2Z.inj_succ (2+2*d)),Z.pow_succ_r by lia. ring.
Qed.
Lemma strO_shape d j : (15|strO d j) /\ (p4 (18+8*d)|strO d j).
Proof.
 destruct (stretched_shape d j) as [A [b B]]. rewrite str_scale in A,B. split.
 - exact (Gauss 15 16336 _ A ltac:(apply Zgcd_1_rel_prime;reflexivity)).
 - apply (Gauss _ 1021).
   + exists b. replace (spanT d) with (2+(18+8*d))%nat in B by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia). rewrite quad_plus in B. change (p4 2) with 16 in B. lia.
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
 rewrite quad_step. unfold ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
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
 { unfold smallO,highO,x. rewrite E. ring_simplify. clear - L;lia. }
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
   + unfold r,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. lia.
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
 { pose proof (pK_big ka ltac:(lia)). unfold h,ageLength,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. clear - D H J K R d;lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+6) h ltac:(unfold h,ageLength,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 6) with 4096 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (amountO ka d j J K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (residueO ka t j h x v K ltac:(clear - P U h;lia) Mv A).
 refine (lvg_PL (ucz3 lin3k_phi.pA) ka 2 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   lam3 (kap3K ka) false h ltac:(lia) lam3_ge ClsOb_cz3 uD_cz3 _ _).
 - change (PL ka 2) with P. apply (third_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 1024 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (upstairs_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 2) with P. change (12*Z.of_nat P+16) with (D03K ka).
   unfold P. rewrite (upstairs_debit ka h x X). exact (third_merge P h h x ltac:(clear - P U h;lia) ltac:(clear - P U h;lia) G B F O).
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
   { exists (p4 (31+16*t-ka)). rewrite <-quad_plus. f_equal. clear - A t;lia. }
   apply (Gauss _ 1021).
   + exists (1+2*z). replace (41+16*t)%nat with (2+(39+16*t))%nat in Z0 by lia. rewrite quad_plus in Z0. change (p4 2) with 16 in Z0. lia.
   + rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
 - exact (upper_tests _ (ageLength ka (2+2*t) k) (v mod mZ (ageLength ka (2+2*t) k)) lam3 (kap3K ka) _ _ _ v H
     (readyO ka t k v ltac:(unfold t;lia) K ltac:(lia) Mv) B eq_refl).
Qed.
End lin3x17_mark.

Module lin3x17_hit.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match
 lin3e507_bill lin3e522_origin lin3e522_width lin3e516_credit lin3e92_crossz lin3e83_law lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin
 lin3e531_accept lin3e28_cert lin3e596_width Znumtheory Zpow_facts lin3e39_inst lin3e514_deficit lin3e93_sweep lin3e596_child lin3x17_mark.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched hitY.
Definition crossO d j := strO d j+4*strO (d+2) j.
Lemma cross_scale d j : crossAge d j=16336*crossO d j.
Proof. unfold crossAge,crossO. rewrite !str_scale. ring. Qed.
Lemma crossO_shape d j : (15|crossO d j) /\ (p4 (18+8*d)|crossO d j) /\ 0<=crossO d j.
Proof.
 destruct (strO_shape d j) as [[a A] [b B]]. destruct (strO_shape (d+2) j) as [[c C] [f F]].
 pose proof (strO_bound d j). pose proof (strO_bound (d+2) j).
 unfold crossO. split;[|split;[|lia]].
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F. replace (18+8*(d+2))%nat with (18+8*d+16)%nat by lia. rewrite (quad_plus (18+8*d) 16). ring.
Qed.
Lemma widthsO ka d j :
 (6<=ka)%nat -> (2<=d /\ j<=d)%nat ->
 exists t r w, fitsCharge ka t r w /\ exists z,crossO d j=w+z*mZ (ka+r-1).
Proof.
 intros K J. destruct (crossO_shape d j) as (U & [v V] & P0).
 destruct (le_dec (ka+12) (18+8*d)) as [B|B].
 - exists 12%nat,12%nat,0. split;[right;repeat split|].
   replace (18+8*d)%nat with ((ka+12)+(18+8*d-(ka+12)))%nat in V by lia.
   rewrite quad_plus in V. exists (v*p4 (18+8*d-(ka+12))).
   unfold mZ. replace (S (ka+12-1)) with (ka+12)%nat by lia.
   rewrite <-p4_eq,V. ring.
 - exists (6+8*d)%nat,(arc d j),(crossO d j). split;[left|exists 0;ring].
   split;[unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia|].
   split.
   { pose proof (room_t (6+8*d-2) ltac:(lia)) as R.
     replace (6+8*d)%nat with (S (S (6+8*d-2))) by lia. rewrite !quad_step.
     unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia. }
   split;[exact U|]. split.
   { exists (v*p4 12). rewrite V. replace (18+8*d)%nat with ((6+8*d)+12)%nat by lia. rewrite (quad_plus (6+8*d) 12). ring. }
   destruct (parts d j) as (Q1 & Q2 & Q3 & Q4). unfold baseLo,baseHi in *. rewrite cross_scale in Q2,Q4. lia.
Qed.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Theorem residue_hit ka a j b c x h w y :
 (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) b=cfL lam3 (a+j) j*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S a+j) j*W2 ka ->
 (exists z, crossO (2+2*a) j=w+z*mZ h) ->
 15*y=(32285+87*w)+p4 ka*(160000+30*w) ->
 hitY (upstairs ka) b c x mod mZ h=y mod mZ h.
Proof.
 intros K W Mb Mc [z B] Y.
 destruct (pairO ka a j h b K W Mb) as [u E].
 destruct (pairO ka (S a) j h c K W Mc) as [v F].
 replace (2+2*S a)%nat with (2+2*a+2)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 ka))).
 set (d:=(2+2*a)%nat) in *.
 assert (R:32285+87*crossO d j+p4 ka*(160000+30*crossO d j)=15*y+z*mZ h*(87+30*p4 ka)).
 { rewrite B,Y. unfold mZ;ring. }
 unfold crossO in R. unfold smallO,highO in E,F.
 unfold skew,mZ in *. ring_simplify in R. ring_simplify in E. ring_simplify in F. ring_simplify. lia.
Qed.
Theorem hitO ka u k b c x :
 (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 let Y:=hitY (upstairs ka) b c x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Mb Mc Y X. set (a:=(u-k)%nat).
 replace u with (a+k)%nat in Mb by (unfold a;lia). replace (S u) with (S a+k)%nat in Mc by (unfold a;lia).
 destruct (widthsO ka (2+2*a) k K ltac:(unfold a;lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 assert (J2:(2*S (h+2)<=P0K ka)%nat).
 { assert (R:(12<=r<=36*ka)%nat) by (destruct B as [((J0 & U0 & R) & _)|(_ & -> & _)];lia).
   pose proof (pK_big ka ltac:(lia)). unfold h,pK in *. lia. }
 pose proof (mod_price _ _ _ X (residue_hit ka a k b c x h w _ K J2 Mb Mc Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3x17_hit.

Module lin3x17_row.
Import lin3e38_k2 lin3h15_base lin3e41_tow lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e504_age lin3e514_deficit lin3e223_place
 lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin lin3e302_pure lin3e42_fast lin3h32_line lin3e229_hit lin3e534_size lin3e580_sound
 lin3e581_paid lin3h32_rows lin3e39_inst Znumtheory Zpow_facts lin3e503_direct lin3e522_exact lin3e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque kap2K lam3 kap3K kapT lamT.
Definition rowRect (e:ldat) (W:Z) (x:nat -> Z) (U K:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ (4<=dP e)%nat /\ 4<=dlam e /\ 0<=W /\
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) /\
 (forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) /\
 (forall u k b c d, (3*k<=2*u+2)%nat -> massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
   0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d)).
Lemma ladder_okR e W U K (Htest:forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v)
 u rs : forall k, ladderG e W u k rs -> (3*(k+length rs)<=2*u+5)%nat -> (u<=U)%nat -> (k+length rs<=S K)%nat -> Forall (okG e) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2 H3;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) H2 ltac:(lia))].
 exact (Htest u k a ltac:(lia) H2 ltac:(lia) A).
Qed.
Definition occurs (c:Z) : Prop := exists u k, (3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma occurs_wt u : occurs (lin3h22_values.wt u).
Proof.
 exists u,0%nat. split;[lia|]. unfold lin3h30_ladder.coefAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
Qed.
Lemma occurs_coef u k : (3*k<=2*u+2)%nat -> occurs (lin3h30_ladder.coefAt u k).
Proof. intro H. exists u,k. exact (conj H eq_refl). Qed.
Lemma occurs_mixed u : occurs (4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u).
Proof.
 exists (S u),1%nat. split;[lia|]. unfold lin3h30_ladder.coefAt. replace (S u-1)%nat with u by lia.
 pose proof (lin3h30_ladder.wt_add u 1) as A. replace (u+1)%nat with (S u) in A by lia. rewrite A.
 change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r. generalize (lin3h22_values.wt u). generalize lam3. clear. intros l w. unfold muL. ring.
Qed.
Lemma coef_cf u k : (k<=u)%nat -> lin3h30_ladder.coefAt u k=cfL lam3 u k*lin3h22_values.wt 0.
Proof. exact (lin3h32_rows.cf_coef u k). Qed.
Lemma mass_two ka u k v : (k<=u)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)) ->
 vL lam3 (kap3K ka) v=cfL lam3 u k*lin3h32_rows.W2 ka.
Proof.
 intros H M. rewrite M,(coef_cf u k H). unfold lin3h32_rows.W2.
 generalize (factor (upperP ka) lam2),(cfL lam3 u k),(lin3h22_values.wt 0),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
 clear. intros. ring.
Qed.
Theorem value_any {LINE_:Line} ka v c : (6<=ka)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (lin3h15_e504_hist.due ka 0)) ->
 occurs c -> lo3K ka<=v<=M3K ka ->
 upper_land (upstairs ka) (Z.to_N v) /\ merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K M (u & k & H & ->) B. destruct LINE_ as [|].
 - exact (lin3x17_mark.markerO ka u k v K H (mass_two ka u k v ltac:(lia) M) B).
 - assert (E:v=lin3e555_age.ageValue ka (u-k) k).
   { apply (lin3h50_bridge.vL_inj lam3 (kap3K ka)); [pose proof lam3_ge;lia|]. rewrite M,lin3e555_age.age_mass.
     rewrite (lin3e596_base.exact_initial ka K). rewrite triple_factor by lia. rewrite <-factor3. unfold lin3e516_origin.anchor. rewrite lin3e504_age.aged_mass.
     pose proof (lin3e504_hist.due_mass ka 2 0 K) as D. rewrite Nat.add_0_r in D. rewrite D.
     rewrite coef_cf by lia. unfold cfL,lin3h22_values.wt.
     change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite !Z.pow_1_r.
     generalize (factor (upperP ka) lam2),(muL lam3^Z.of_nat k),(lam3^Z.of_nat (u-k)),(muL lam2),(lam2^2),(vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)).
     clear. intros. ring. }
   rewrite E in *. exact (lin3e596_marker.marker_at_age ka (u-k) k K ltac:(lia) B).
Qed.
Theorem hit_two ka kc jc kk u k b c d : (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 u k) b -> massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 (S u) k) c ->
 0<=hitY (upstairs ka) b c d -> lin3e581_paid.accepts (upstairs ka) (hitY (upstairs ka) b c d).
Proof.
 intros K H Mb Mc Y0.
 destruct (lin3x17_hit.hitO ka u k b c d K H Mb Mc Y0) as [h W].
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate.
 change (2*S (upstairs ka)+2)%nat with (lin3e534_size.extent ka). rewrite W. reflexivity.
Qed.
End lin3x17_row.

Module lin3h32_band.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h17_limit lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e223_place lin3e27_geo
 lin3h15_e504_hist lin3h20_admt lin3h22_values lin3e252_poly lin3e252_formula lin3e252_range lin3e236_deposit lin3e302_slope lin3e302_pure lin3e38_lvl.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma coefficient4 a :
 multiplier lam3 (128*a) (1024*a^2)=weight4*(10+(lam3-1)*lift4 a).
Proof.
 unfold multiplier,spread,slope,lamNext,muL,lift4,slope4,weight4. rewrite lam3_num. cbv zeta. ring.
Qed.
Lemma factor4L P :
 factor P lam3=weight4*(10+(lam3-1)*lift4 (4^Z.of_nat P)).
Proof.
 unfold factor. rewrite <-coefficient4. f_equal.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5.
 rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. ring.
Qed.
Lemma room4 V B M a kap : 1<=kap -> kap<=V -> 2^1100*lam3*V<=(lam3-1)*B+kap -> B<=M -> 4*M<=a -> 2^1100*V<=a.
Proof. rewrite lam3_num. lia. Qed.
Lemma lam3_room : 2^1100*lam3<=lam3^9.
Proof. rewrite lam3_num. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma coef_pos u k : 0<coefAt u k.
Proof. pose proof (coef_low u k). pose proof (wt_pos 0). lia. Qed.
Lemma m3_quarter ka : 4*M3K ka<=4^Z.of_nat (front3 ka).
Proof.
 unfold M3K. change (PL ka 2) with (front3 ka).
 pose proof (Z.mul_div_le (4^Z.of_nat (front3 ka)-(12*Z.of_nat (front3 ka)+16)) 4 ltac:(lia)). lia.
Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Lemma third_room ka c u0 U : (9<=ka)%nat -> (4*U+24<=811)%nat -> mass ka c u0 -> 0<=u0 -> 0<c ->
 2^1100*lam3*c<=wt U -> tiny4 ka u0.
Proof.
 intros K HU E U0 C0 CU. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3h17_limit.origin_small ka (4*U+24) ltac:(clear - K6;lia) ltac:(clear - HU;lia)) as H.
 pose proof (kap3_positive ka ltac:(lia)) as J.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 split;[exact U0|]. split;[exact J|].
 pose proof (m3_quarter ka) as Q4.
 unfold massAt in E. revert E T.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E T.
 assert (V1:kap3K ka<=vL lam3 (kap3K ka) u0) by (unfold vL;pose proof lam3_four;(clear - H0 U0;nia)).
 assert (Y:0<=f*m).
 { replace (f*(c*m)) with (c*(f*m)) in E by ring. apply (proj1 (Z.mul_nonneg_cancel_l _ _ C0)). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y CU) as A.
 replace (2^1100*lam3*c*(f*m)) with (2^1100*lam3*(f*(c*m))) in A by ring.
 replace (wt U*(f*m)) with (f*(wt U*m)) in A by ring. rewrite <-E,<-T in A. unfold vL in A at 2.
 exact (room4 _ _ _ _ _ J V1 A Hi Q4).
Qed.
End lin3h32_band.

Module lin3x34_four.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width
 lin3e493_match lin3e511_price lin3e507_bill lin3s7_blk lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz
 lin3e83_law lin3e229_hit lin3e531_accept lin3e555_age lin3e252_amount lin3e252_range lin3e236_deposit lin3e538_size lin3e39_inst lin3e39_link
 lin3e41_fin lin3e40_w4 lin3e516_digit lin3e567_pair lin3e567_class lin3e538_credit lin3e567_size lin3e39_ncfz lin3e40_x lin3e538_unit lin3e538_merge
 lin3e538_value lin3e538_tests lin3e40_lvg lin3e40_reg lin3e38_lvl lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_words
 lin3e93_sweep Znumtheory Zpow_facts lin3e575_gate.
Local Open Scope Z_scope.
Local Notation strO := lin3x17_mark.strO.
Local Notation cfL := lin3h32_line.cfL.
Local Notation W2 := lin3h32_rows.W2.
Local Notation factor := lin3e302_pure.factor.
Local Opaque lin3e38_k2.kap2K stretched hitY budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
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
 rewrite !quad_step. unfold walkWidth,width4,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO in *. lia.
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
   unfold lowO,highO. clear - B D E G T U r t;lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r,walkWidth,width4;(clear - A D H T V X r t x;lia)).
   clear - A H V M. nia.
 - apply (next_credit _ t ka r (lowO d b0 j));try lia.
   + unfold r,walkWidth,width4,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO. lia.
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
 { pose proof (scale_room ka ltac:(unfold spanO in K,D;lia)). unfold h,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+8) h ltac:(unfold h,walkWidth,width4,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 8) with 65536 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (amount_four ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (residue_four ka a b j h x v K ltac:(clear - P U h;lia) Mv A). unfold baseShift.
 destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 refine (lvg_PL ucb3 ka 3 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   (lamT 2) (kapT ka 2) false h ltac:(lia) (lamT_ge 2) HC HD _ _).
 - change (PL ka 3) with P. apply (next_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 16 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (top_value ka h x ltac:(clear - K;lia) ltac:(fold P;(clear - F P U d h;lia)) X).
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
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia)) as C.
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
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO in *;lia.
 - split.
   + pose proof (room_t (t-6) ltac:(lia)).
     replace t with (S (S (S (S (S (S (t-6))))))) at 1 by lia. rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia.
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
   destruct (lin3e597_fixed.regular_frozen_words k y (PeanoNat.Nat.lt_le_incl _ _ K) E M) as (W & S0 & T0 & F & C).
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
End lin3x34_four.

Module lin3h46_bridge.
Import Znumtheory Zpow_facts lin3e41_tow lin3h30_ladder lin3e41_fin lin3h32_line lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation lad := (@ladder true).
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation e2 ka := (d3K ka 17 17 0).
Lemma ladder_bridge ka u rs : forall k, (k+length rs<=S u)%nat -> lad ka u k rs -> ladderG (e2 ka) (W2 ka) u k rs.
Proof.
 induction rs as [|v t IH];intros k Hk L;[exact I|].
 cbn [length] in Hk. destruct L as (M & L). split.
 - apply (proj2 (lin3h32_rows.mass_bridge ka _ v)). cbn [dlam d3K]. rewrite <-lam3_T,<-(cf_coef u k ltac:(lia)). exact M.
 - exact (IH (S k) ltac:(lia) L).
Qed.
End lin3h46_bridge.

Module lin3x21_hit.
Import lin3e35_kap lin3e27_geo lin3e481_width lin3e92_crossz lin3e83_law lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e531_accept
 lin3e28_cert lin3e596_width Znumtheory Zpow_facts lin3e39_inst lin3e514_deficit lin3e596_child lin3x17_hit.
Local Open Scope Z_scope.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched hitY.
Theorem hitU ka u k :
 (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 exists h, forall b c x,
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 let Y:=hitY (upstairs ka) b c x in
 0<=Y -> winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age. set (a:=(u-k)%nat).
 destruct (widthsO ka (2+2*a) k K ltac:(unfold a;lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h. intros b c x Mb Mc Y X.
 replace u with (a+k)%nat in Mb by (unfold a;lia). replace (S u) with (S a+k)%nat in Mc by (unfold a;lia).
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 assert (J2:(2*S (h+2)<=P0K ka)%nat).
 { assert (R:(12<=r<=36*ka)%nat) by (destruct B as [((J0 & U0 & R) & _)|(_ & -> & _)];lia).
   pose proof (pK_big ka ltac:(lia)). unfold h,pK in *. lia. }
 pose proof (mod_price _ _ _ X (residue_hit ka a k b c x h w _ K J2 Mb Mc Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
Definition hitCert (ka u k h:nat) : Prop := forall b c x,
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 0<=hitY (upstairs ka) b c x -> winC (extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c x) mod 4^N.of_nat (S h))=true.
Theorem hit_cert ka u k : (6<=ka)%nat -> (3*k<=2*u+2)%nat -> exists h, hitCert ka u k h.
Proof. exact (hitU ka u k). Qed.
End lin3x21_hit.

Module lin3x21_row.
Import lin3e38_k2 lin3h30_ladder lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e302_pure lin3e229_hit lin3e534_size
 lin3e39_inst lin3e28_cert Znumtheory Zpow_facts.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seedM ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma mixed_coef u : 4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u=lin3h30_ladder.coefAt (S u) 1.
Proof.
 unfold lin3h30_ladder.coefAt. replace (S u-1)%nat with u by lia.
 pose proof (lin3h30_ladder.wt_add u 1) as A. replace (u+1)%nat with (S u) in A by lia. rewrite A.
 change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r. generalize (lin3h22_values.wt u). generalize lam3. clear. intros l w. unfold muL. ring.
Qed.
Theorem hit_coef ka u k h b c d : lin3x21_hit.hitCert ka u k h -> (k<=u)%nat ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*(lin3h30_ladder.coefAt (S u) k*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H L Mb Mc Y. exact (H b c d (lin3x17_row.mass_two ka u k b L Mb) (lin3x17_row.mass_two ka (S u) k c ltac:(lia) Mc) Y).
Qed.
Theorem hit_mixed ka u h b c d : lin3x21_hit.hitCert ka (S u) 1 h ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*((4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u)*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*((4*lin3h22_values.wt (S (S u))-3*lin3h22_values.wt (S u))*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H Mb Mc Y. rewrite mixed_coef in Mb,Mc. exact (hit_coef ka (S u) 1 h b c d H ltac:(lia) Mb Mc Y).
Qed.
End lin3x21_row.
