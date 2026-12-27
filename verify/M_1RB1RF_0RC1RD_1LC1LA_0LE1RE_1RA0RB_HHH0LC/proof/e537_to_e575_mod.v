(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e246_to_i25_sizes e267_to_e581_range e30_to_e40_chk e38_to_e579_speed e38_to_e772_index
 e39_to_e523_paid e39_to_w08_pow e481_to_e597_fixed e491_to_e706_join e499_to_e512_hit e503_to_e537_digit e503_to_e538_tests e505_to_e537_single
 e516_credit_to_credit e516_to_e715_compare e522_to_e566_weight e522_to_e567_amount e534_to_e575_words e547_to_h17_limit e554_to_e596_variation
 e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3e538_value.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e537_test.
Import lin3e20_zone lin3e503_direct lin3e514_deficit lin3e40_w4 lin3e537_cross lin3e537_single lin3e537_digit lin3e39_ncfz lin3e41_fin lin3e15_ucls.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e271_full.train_cost lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e258_forecast.forecast.
Definition fourthTests ka x :=
 let C:=Pnx (upstairs ka) in
 single_land C (Z.to_N x) /\ merge_test C (D04K ka) x.
End lin3e537_test.

Module lin3e596_digit.
Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e83_law lin3e92_crossz lin3e238_poly lin3e238_range lin3e504_hist
 lin3e504_age lin3e511_scale lin3e511_rem lin3e512_range lin3e516_order lin3e516_origin lin3e516_digit lin3e554_source lin3e555_age lin3e9_inv
 lin3e39_link lin3e555_class lin3e596_base lin3e93_sweep.
Local Opaque kap2K lam3 kap3K aged lin3h15_e504_hist.due lin3e237_amount.budget3.
Lemma root_digit ka : (6<=ka)%nat -> odd_at 25 (15*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intro K.
 assert (W:(2*26<=P0K ka)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia. }
 destruct (pay_base ka 0 26 ltac:(lia) W) as (a & X).
 destruct (fee_mod ka 26 ltac:(lia) W) as (b & Y).
 assert (Z:exists t,comp ka 0 0=p4 25*(1+2*t)).
 { unfold lin3h16_e511_rem.comp. change (weight 0 0) with (273537564925*1479*1021^3*p4 25).
   set (m:=273537564925*1479*1021^3).
   exists ((87*m-1)/2+15*m*p4 ka).
   change ((87*m-1)/2) with 18730597595172823444235512.
   unfold m. ring. }
 destruct Z as [t T]. rewrite T in X.
 change (p4 26) with (4*p4 25) in X,Y.
 change (p4 25) with 1125899906842624 in X,Y.
 exists (-(lam2-1)*t-lam2/2+2*((lam2-1)*a+b)).
 unfold vL,lam2 in *. change (p4 25) with 1125899906842624. lia.
Qed.
Lemma root_date_digit ka d : (6<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (due ka d)).
Proof.
 intro K. induction d as [|d IH];[exact (root_digit ka K)|].
 replace (25+8*S d)%nat with (8+(25+8*d))%nat by lia.
 rewrite due_step by lia.
 change (lam2*due ka d+kap2K ka) with (scG lam2 (kap2K ka) (due ka d)).
 rewrite vL_scG. rewrite (Z.mul_comm lam2),Z.mul_assoc,Z.mul_comm.
 apply odd_times;[exists 521220;reflexivity|exact IH].
Qed.
Lemma root_anchor_digit ka d : (6<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (anchor ka d)).
Proof.
 intro K. unfold anchor. generalize (d-1)%nat. intro j.
 induction j as [|j IH].
 - exact (root_date_digit ka d K).
 - rewrite age_more,age_law. rewrite (Z.mul_comm (muL lam2)),Z.mul_assoc,Z.mul_comm.
   apply odd_unit;[exists 136634826750;reflexivity|exact IH].
Qed.
Lemma initial_digit ka t :
 (6<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageBase ka t)).
Proof.
 intro K. induction t as [|t IH].
 - change (ageBase ka 0) with (initialUpper ka).
   rewrite exact_initial,triple_factor by lia.
   rewrite (Z.mul_comm (weight3*_)),Z.mul_assoc,Z.mul_comm.
   exact (odd_unit _ _ _ (factor_odd _) (root_anchor_digit ka 2 K)).
 - change (ageBase ka (S t)) with (scG lam3 (kap3K ka) (ageBase ka t)).
   rewrite vL_scG. replace (41+16*S t)%nat with (16+(41+16*t))%nat by lia.
   rewrite (Z.mul_comm lam3),Z.mul_assoc,Z.mul_comm.
   exact (odd_times _ _ _ _ upper_ticks IH).
Qed.
Lemma regular_digit ka t j :
 (6<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageValue ka t j)).
Proof.
 intro K. induction j as [|j IH];[exact (initial_digit ka t K)|].
 change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
 rewrite vL_reG. rewrite (Z.mul_comm (muL lam3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_unit _ _ _ upper_ages IH).
Qed.
Theorem regular_class_iff ka t j :
 (6<=ka)%nat ->
 (ageValue ka t j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*t)%nat).
Proof.
 intro K. unfold c3h,c3K.
 rewrite (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime).
 unfold mZ. rewrite <-p4_eq,(odd_width _ _ _ (regular_digit ka t j K)). lia.
Qed.
End lin3e596_digit.

Module lin3e567_class.
Import lin3e27_geo lin3e9_inv lin3e555_age Znumtheory lin3e252_amount lin3e252_range lin3e39_inst lin3e39_link lin3e41_fin lin3e40_w4 lin3e555_class
 lin3e516_digit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e229_hit.hitY budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
Definition diagonalAge k a b j :=
 Nat.iter j (reG (lamT 2) (kapT k 2)) (budget4 k (ageValue k a b)).
Lemma fourth_prime : rel_prime 4 (15*(lamT 2-1)).
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma fourth_late k a b j :
 (60<=k)%nat -> (k+10<=41+16*a)%nat ->
 diagonalAge k a b j mod mZ (k+9)=c4h k.
Proof.
 intros K H. rewrite c4h_eq.
 apply (proj2 (class_divides _ _ _ _ _
    (res_tower k (k+9) 2 ltac:(lia) (Hj9 k ltac:(lia))) fourth_prime)).
 unfold diagonalAge,mZ. rewrite <-p4_eq.
 pose proof (proj2 (odd_width _ _ (S (k+9)) (lin3e596_digit.regular_digit k a b ltac:(lia))) ltac:(lia)) as D.
 induction j as [|j IH].
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (budget4 k (ageValue k a b))). rewrite (fourth_factor k (ageValue k a b)) by lia.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact D.
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (reG (lamT 2) (kapT k 2) (diagonalAge k a b j))). rewrite vL_reG.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact IH.
Qed.
End lin3e567_class.

Module lin3e567_pair.
Import lin3e35_kap lin3e27_geo lin3e9_inv lin3e20_zone lin3e223_place lin3e522_origin lin3e514_deficit lin3e555_age Znumtheory lin3e252_amount
 lin3e252_formula lin3e252_range lin3e252_poly lin3e236_deposit lin3e538_residue lin3e538_size lin3e39_inst lin3e555_pair.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY budget4 lift4 lam3 kap3K weight4 lamT kapT.
Lemma update_charge P y b m q z L w l f g a u v :
 15*(-3*P-9-y)=f+a+u*m ->
 15*b= -(l-1)*a+v*m ->
 L-1=w*(l-1) ->
 let r:=18*P+17-64*(q*m)+10*y+(g+q*m*z)*b in
 let s:=w*(10+(l-1)*(g+q*m*z))*b in let A:=(10+(l-1)*g)*a in
 exists i j,15*(-3*(4*P+8)-9-r)=600+10*f+A+i*m /\
     15*s= -(L-1)*A+j*m.
Proof.
 intros E V W r s A.
 exists (10*u-g*v+15*q*(64-z*b)),(w*((10+(l-1)*g)*v+(l-1)*q*z*(15*b))).
 split.
 - replace (15*(-3*(4*P+8)-9-r)) with
     (600+10*(15*(-3*P-9-y))-g*(15*b)+15*q*(64-z*b)*m) by (unfold r;ring).
   rewrite E,V. unfold A. ring.
 - replace (15*s) with (w*((10+(l-1)*g)*(15*b)+(l-1)*q*z*(15*b)*m)) by (unfold s;ring).
   rewrite W,V. unfold A. ring.
Qed.
Lemma fourth_weight : lamT 2-1=weight4*(lam3-1).
Proof. reflexivity. Qed.
Definition tilt k a b := lin3e538_size.multiplier*(muL lam3^Z.of_nat b*variation k (2+2*a)).
Definition slopeBase k := 600+10*floorPart k.
Definition baseShift k := -3*Z.of_nat (Pnx (upstairs k))-9.
End lin3e567_pair.

Module lin3e597_res.
Import lin3e35_kap lin3e27_geo lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e507_bill lin3e522_origin lin3e522_turn lin3e514_deficit
 lin3e229_hit lin3e555_age Znumtheory lin3e252_amount lin3e252_formula lin3e252_range lin3e236_deposit lin3e538_residue lin3e538_size lin3e39_inst
 lin3e567_pair lin3e567_class lin3e567_size lin3e575_scale lin3e596_variation lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K stretched hitY budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
Lemma transfer_regular k a b h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=budget4 k (ageValue k a b) in
 exists u v,15*(baseShift k-y)=slopeBase k+tilt k a b+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*tilt k a b+v*mZ h.
Proof.
 intros K W y. destruct (regular_pair k a b h K W) as (u & v & E & V).
 set (P:=upstairs k). assert (T:(S h<=P)%nat) by (unfold P,upstairs,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold (mZ h) in Q.
 destruct (lift4_zero (4^Z.of_nat P)) as [z Z0].
 unfold y. rewrite (fourth_factor k _ ltac:(clear - K;lia)),(fourth_shift k _ ltac:(clear - K;lia)),(cost_const4 k ltac:(clear - K;lia)).
 change (front3 k) with P. rewrite Z0,Q.
 unfold baseShift. fold P. replace (Z.of_nat (Pnx P)) with (4*Z.of_nat P+8) by (unfold Pnx;lia).
 exact (update_charge (Z.of_nat P) _ _ _ q z _ _ _ _ (lift4 0) _ _ _ E V fourth_weight).
Qed.
Lemma lift_regular k a b j h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=diagonalAge k a b j in let A:=muL (lamT 2)^Z.of_nat j*tilt k a b in
 exists u v,15*(baseShift k-y)=slopeBase k+A+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*A+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL (lamT 2)^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (transfer_regular k a b h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL (lamT 2)*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Local Transparent stretched.
Lemma walk_regular k a b j h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(baseShift k-diagonalAge k a b j)=walkLow d b j+p4 k*walkHigh d b j+u*mZ h.
Proof.
 intros K W d. destruct (lift_regular k a b j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
Lemma cross_regular k a b j x h w y :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 (exists z,crossing4 (2+2*a) b j=w+z*mZ h) ->
 15*y=(323285+87*w)+p4 k*(1600000+30*w) ->
 hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x mod mZ h=y mod mZ h.
Proof.
 intros K W [z B] Y.
 destruct (walk_regular k a b j h K W) as [u E].
 destruct (walk_regular k (a+2) (b+2) j h K W) as [v F].
 replace (2+2*(a+2))%nat with (2+2*a+4)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 k))).
 unfold crossing4 in B. unfold walkLow,walkHigh,baseShift,mZ in *.
 ring_simplify in E. ring_simplify in F.
 assert (A:87*walkScale (2+2*a) b j+348*walkScale (2+2*a+4) (b+2) j+
    30*p4 k*walkScale (2+2*a) b j+120*p4 k*walkScale (2+2*a+4) (b+2) j=
    (87+30*p4 k)*(w+z*4^Z.of_nat (S h))).
 { rewrite <-B. ring. }
 ring_simplify in A. ring_simplify in Y. ring_simplify. lia.
Qed.
End lin3e597_res.

Module lin3e567_residue.
Import lin3e35_kap lin3e27_geo lin3e9_inv lin3e493_match lin3e522_origin lin3e522_turn Znumtheory lin3e538_size lin3e39_inst lin3e567_pair
 lin3e567_class lin3e567_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
Theorem walk_residue k a b j h x :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 15*Z.of_N x=walkLow (2+2*a) b j+p4 k*walkHigh (2+2*a) b j ->
 diagonalAge k a b j mod mZ h=(baseShift k-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (lin3e597_res.lift_regular k a b j h ltac:(lia) W) as (u & v & E & _).
 apply (cancel15 _ _ _ u).
 replace (15*(baseShift k-Z.of_N x-diagonalAge k a b j)) with
    (15*(baseShift k-diagonalAge k a b j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
End lin3e567_residue.

Module lin3e567_ready.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e511_price lin3e522_width
 lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law Znumtheory lin3e538_size lin3e39_inst lin3e40_w4 lin3e567_pair lin3e567_class
 lin3e567_size lin3e567_residue lin3e567_amount lin3e39_ncfz lin3e40_x lin3e538_unit lin3e538_merge lin3e538_value lin3e40_lvg lin3e40_reg lin3e38_lvl
 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4
 lamT kapT.
Theorem walk_ready ka a b j :
 let d:=(2+2*a)%nat in
 (8<=d /\ b<=d /\ 4*j<=d)%nat -> (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b j-1)%nat in
 LvG ucb3 (Pnx (upstairs ka)) h (diagonalAge ka a b j mod mZ h)
  (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka).
Proof.
 intros d R K D h. set (P:=Pnx (upstairs ka)).
 assert (U:(5<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold h,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,localSpan,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+8) h ltac:(unfold h,walkWidth,width4,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 8) with 65536 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (walk_amount ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (walk_residue ka a b j h x K ltac:(clear - P U h;lia) A). unfold baseShift.
 destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 refine (lvg_PL ucb3 ka 3 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   (lamT 2) (kapT ka 2) false h ltac:(lia) (lamT_ge 2) HC HD _ _).
 - change (PL ka 3) with P. apply (next_landing P h _ x ltac:(clear - K P U d h;lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 16 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (top_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 3) with P. change (12*Z.of_nat P+16) with (D04K ka).
   unfold P. rewrite (top_debit ka h x X). exact (next_merge P h h x ltac:(clear - P U h;lia) ltac:(clear - P U h;lia) G B F O).
Qed.
End lin3e567_ready.

Module lin3e567_tests.
Import lin3e9_inv lin3e20_zone lin3e514_deficit Znumtheory lin3e39_inst lin3e40_w4 lin3e567_class lin3e567_size lin3e538_tests lin3e537_test
 lin3e567_ready.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4
 lamT kapT.
Theorem diagonal_tests k a b j :
 let d:=(2+2*a)%nat in let v:=diagonalAge k a b j in
 (60<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 destruct (le_dec (k+10) (41+16*a)) as [L|L].
 - exact (next_tests P (k+9) (c4h k) (lamT 2) (kapT k 2) _ _ _ v H
     (lvg4_K k ltac:(lia)) B (fourth_late k a b j K L)).
 - set (h:=(k+walkWidth d b j-1)%nat).
   exact (next_tests P h (v mod mZ h) (lamT 2) (kapT k 2) _ _ _ v H
     (walk_ready k a b j J K ltac:(unfold localSpan;lia)) B eq_refl).
Qed.
End lin3e567_tests.

Module lin3e575_mod.
Import lin3e35_kap lin3e508_dist lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e507_bill lin3e522_origin lin3e522_turn lin3e514_deficit
 lin3e229_hit Znumtheory lin3e538_size lin3e567_pair lin3e567_class lin3e567_size lin3e567_residue lin3e575_fit lin3e575_scale lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K stretched hitY lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_poly.weight4
 lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma fitted_width k d b j :
 (60<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 exists t r w,frozenFit k t r w /\
 exists z,crossing4 d b j=w+z*mZ (k+r-1).
Proof.
 intros K (D & B & J). destruct (le_dec (k+14) (localSpan d)) as [L|L].
 - exists 14%nat,14%nat,0. split.
   + unfold frozenFit. change (p4 14) with 268435456. repeat split;try lia;exists 0;ring.
   + destruct (proj2 (crossing_shape d b j)) as [v V].
     replace (localSpan d) with ((k+14)+(localSpan d-(k+14)))%nat in V by lia.
     rewrite quad_plus in V. exists (v*p4 (localSpan d-(k+14))).
     unfold mZ. replace (S (k+14-1)) with (k+14)%nat by lia.
     rewrite <-p4_eq,V. ring.
 - exists (localSpan d-14)%nat,(span4 d b j),(crossing4 d b j). split;[apply fit_crossing;lia|].
   exists 0. ring.
Qed.
Local Transparent stretched.
End lin3e575_mod.
