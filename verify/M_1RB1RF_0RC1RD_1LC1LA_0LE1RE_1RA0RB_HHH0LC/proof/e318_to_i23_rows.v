(* 75 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e108_to_xv8_fall e15_to_e17_bval e206_to_e482_bill e210_to_e690_price
 e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e272_to_e424_suffix e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e33_to_e108_tow e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e40_to_e273_merge e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate
 e522_to_e596_marker e53_to_e231_rear e540_to_e559_prefix e575_fit_to_words e678_to_e695_band e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e323_base.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e555_order.
Import lin3e27_geo lin3e39_inst lin3e554_source lin3e554_guard lin3e555_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
Lemma gain_order l u j v k :
 2<=l -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 gainAt l u j<=gainAt l v k.
Proof.
 intros L J B U I. unfold gainAt. transitivity (muL l^Z.of_nat j*l^Z.of_nat (v-j)).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_r;lia.
 - replace (v-j)%nat with ((k-j)+(v-k))%nat by lia.
   replace (Z.of_nat k) with (Z.of_nat j+Z.of_nat (k-j)) by lia.
   rewrite Nat2Z.inj_add,!Z.pow_add_r by lia. rewrite Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
Lemma measured_value ka u j :
 (j<=u)%nat -> vL lam3 (kap3K ka) (upperValue ka u j)=
 gainAt lam3 u j*vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro J. rewrite age_at,age_mass by exact J. unfold gainAt. ring. Qed.
End lin3e555_order.

Module lin3e537_test.
Import lin3e20_zone lin3e503_direct lin3e514_deficit lin3e40_w4 lin3e39_ncfz lin3e15_ucls.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fourthTests ka x :=
 let C:=Pnx (upstairs ka) in
 lin3e15_ucls.LandG lin3e39_ncfz.ucb3 C (Z.to_N x) /\ merge_test C (D04K ka) x.
End lin3e537_test.

Module lin3e567_class.
Import lin3e27_geo lin3e9_inv lin3e555_age Znumtheory lin3e252_amount lin3e252_range lin3e39_inst lin3e39_link lin3e41_fin lin3e40_w4 lin3e516_digit
 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque budget4 lamT kapT.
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

Module lin3e567_identify.
Import lin3e257_exit lin3e554_guard lin3e549_fee lin3e549_weight lin3e549_field lin3e566_stream lin3e566_core lin3e566_law lin3e259_origin lin3e555_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Lemma calculated d r h : rowReady d r h ->
 rowSend d r h=
 (income d (rowCore d r h)+60+linkPhi d (nextCore d (rowCore d r h)))/15.
Proof.
 intros (D & R & A & B & H).
 unfold rowSend. rewrite step_core by exact (proj1 (proj2 D)).
 pose proof (restored_token _ _ H) as T. fold (rowGap d r h) in T.
 pose proof (fromRow_exact _ _ D A) as J.
 pose proof (toRow_exact _ _ _ D R B H) as Y.
 symmetry. apply exact_quotient;[lia|]. lia.
Qed.
Lemma base_core k h :
 coreAt k h=ageValue k (3+2*h) (1+2*h).
Proof.
 unfold coreAt,rowCore,cycleCore. rewrite scale3_here,offset3_here.
 change (upperValue k (4+4*h) (1+2*h)=ageValue k (3+2*h) (1+2*h)).
 rewrite age_at by lia. replace (4+4*h-(1+2*h))%nat with (3+2*h)%nat by lia. reflexivity.
Qed.
End lin3e567_identify.

Module lin3e538_size.
Import lin3e508_dist lin3e511_scale lin3e39_inst lin3e522_turn lin3e522_width lin3e252_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lift4 lam3.
Definition multiplier := 10+(lam3-1)*lift4 0.
Definition scaled4 d j := multiplier*stretched d j.
Definition width4 d j := (ageWidth d j+400)%nat.
Lemma factor_limit : 1<=multiplier<=p4 400.
Proof. vm_compute. split;discriminate. Qed.
Lemma scale_bound4 d j :
 1<=scaled4 d j /\ 65536*scaled4 d j<=p4 (width4 d j).
Proof.
 destruct factor_limit as [A B]. destruct (stretched_bound d j) as [L U].
 unfold scaled4,width4. rewrite quad_plus. split;[nia|].
 replace (65536*(multiplier*stretched d j)) with (65536*stretched d j*multiplier) by ring.
 apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma factors4 d j : (15|scaled4 d j) /\ (p4 (spanT d)|scaled4 d j).
Proof.
 destruct (stretched_shape d j) as [A B].
 unfold scaled4. split;apply Z.divide_mul_r;assumption.
Qed.
End lin3e538_size.

Module lin3e567_pair.
Import lin3e35_kap lin3e27_geo lin3e20_zone lin3e522_origin lin3e514_deficit Znumtheory lin3e252_range lin3e538_size lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque lam3 weight4 lamT.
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

Module lin3e567_size.
Import lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e522_width lin3e516_credit Znumtheory lin3e538_size lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lamT.
Definition localSpan d := (16+8*d)%nat.
Definition walkWidth d b j := (width4 d b+300*j)%nat.
Definition walkScale d b j := muL (lamT 2)^Z.of_nat j*scaled4 d b.
Definition walkLow d b j := 64600+87*walkScale d b j.
Definition walkHigh d b j := 320000+30*walkScale d b j.
Lemma age_limit4 j :
 1<=muL (lamT 2)^Z.of_nat j<=p4 (300*j).
Proof.
 assert (A:1<=muL (lamT 2)<=p4 300) by (vm_compute;split;discriminate).
 induction j as [|j IH].
 - change (1<=1<=1). lia.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (300*S j)%nat with (300+300*j)%nat by lia. rewrite quad_plus.
   split;nia.
Qed.
Lemma walk_size d b j :
 1<=walkScale d b j /\ 65536*walkScale d b j<=p4 (walkWidth d b j).
Proof.
 destruct (scale_bound4 d b) as [L U]. destruct (age_limit4 j) as [A B].
 unfold walkWidth,walkScale. rewrite quad_plus.
 split;[nia|]. replace (65536*(muL (lamT 2)^Z.of_nat j*scaled4 d b)) with
   (65536*scaled4 d b*muL (lamT 2)^Z.of_nat j) by ring.
 apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma walk_shape d b j :
 (15|walkScale d b j) /\ (p4 (localSpan d)|walkScale d b j).
Proof.
 destruct (factors4 d b) as [A [v F]]. unfold walkScale. split;apply Z.divide_mul_r;[exact A|].
 replace (spanT d) with (localSpan d+4)%nat in F by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,localSpan;lia).
 rewrite quad_plus in F. exists (v*p4 4). rewrite F. ring.
Qed.
Lemma walk_room d b j :
 (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 240*Z.of_nat (walkWidth d b j)<=p4 (localSpan d).
Proof.
 intro B. set (t:=localSpan d). pose proof (room_t (t-3) ltac:(unfold t,localSpan;lia)).
 replace t with (S (S (S (t-3)))) at 1 by (unfold t,localSpan;lia).
 rewrite !quad_step. unfold walkWidth,width4,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,localSpan in *. lia.
Qed.
End lin3e567_size.

Module lin3e575_scale.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e522_width lin3e516_credit Znumtheory lin3e538_size lin3e567_size lin3e575_fit lin3e93_sweep.
Local Open Scope Z_scope.
Definition crossing4 d b j :=
 walkScale d b j+4*walkScale (d+4) (b+2) j.
Definition span4 d b j := (walkWidth (d+4) (b+2) j+4)%nat.
Lemma crossing_shape d b j :
 (15|crossing4 d b j) /\ (p4 (localSpan d)|crossing4 d b j).
Proof.
 destruct (walk_shape d b j) as [A B]. destruct (walk_shape (d+4) (b+2) j) as [C D].
 unfold crossing4. split;apply Z.divide_add_r;try assumption;apply Z.divide_mul_r;try assumption.
 eapply Z.divide_trans;[|exact D]. unfold localSpan.
 replace (16+8*(d+4))%nat with (16+8*d+32)%nat by lia.
 rewrite (quad_plus _ 32). apply Z.divide_factor_l.
Qed.
Lemma crossing_size d b j :
 1<=crossing4 d b j /\
 32*(323285+87*crossing4 d b j)<=p4 (span4 d b j) /\
 32*(1600000+30*crossing4 d b j)<=p4 (span4 d b j).
Proof.
 destruct (walk_size d b j) as [L U]. destruct (walk_size (d+4) (b+2) j) as [A B].
 pose proof (quad_le (walkWidth d b j) (walkWidth (d+4) (b+2) j)
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia)) as C.
 pose proof (quad_le 12 (walkWidth (d+4) (b+2) j) ltac:(unfold walkWidth,width4;lia)) as E.
 change (p4 12) with 16777216 in E.
 unfold crossing4,span4. rewrite quad_plus. change (p4 4) with 256. lia.
Qed.
Lemma fit_crossing k d b j :
 (60<=k -> 8<=d -> b<=d -> 4*j<=d -> localSpan d<k+14 ->
 frozenFit k (localSpan d-14) (span4 d b j) (crossing4 d b j))%nat.
Proof.
 intros K D B J T. pose proof (crossing_size d b j) as (L & A & C).
 destruct (crossing_shape d b j) as [M [v V]].
 set (t:=(localSpan d-14)%nat).
 split.
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,t,localSpan in *;lia.
 - split.
   + pose proof (room_t (t-3) ltac:(unfold t,localSpan;lia)).
     replace t with (S (S (S (t-3)))) at 1 by (unfold t,localSpan;lia). rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,t,localSpan in *;lia.
   + split;[exact M|]. split;[|lia].
     exists (v*p4 14). rewrite V.
     replace (localSpan d) with (t+14)%nat at 1 by (unfold t,localSpan;lia).
     rewrite quad_plus. ring.
Qed.
End lin3e575_scale.

Module lin3e597_res.
Import lin3e35_kap lin3e27_geo lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e507_bill lin3e522_origin lin3e522_turn lin3e514_deficit
 lin3e229_hit lin3e555_age Znumtheory lin3e252_amount lin3e252_range lin3e236_deposit lin3e538_residue lin3e538_size lin3e39_inst lin3e567_pair
 lin3e567_class lin3e567_size lin3e575_scale lin3e596_variation lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched hitY budget4 lift4 lamT kapT.
Lemma transfer_regular k a b h :
 (4<=k)%nat -> (2*S h<=P0K k)%nat ->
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
 (4<=k)%nat -> (2*S h<=P0K k)%nat ->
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
 (4<=k)%nat -> (2*S h<=P0K k)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(baseShift k-diagonalAge k a b j)=walkLow d b j+p4 k*walkHigh d b j+u*mZ h.
Proof.
 intros K W d. destruct (lift_regular k a b j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
Lemma cross_regular k a b j x h w y :
 (4<=k)%nat -> (2*S h<=P0K k)%nat ->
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
Import lin3e35_kap lin3e9_inv lin3e493_match lin3e522_origin lin3e522_turn Znumtheory lin3e538_size lin3e567_pair lin3e567_class lin3e567_size lin3e93_sweep.
Local Open Scope Z_scope.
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

Module lin3e567_tests.
Import lin3e35_kap lin3e510_size lin3e511_scale lin3e9_inv lin3e20_zone lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law Znumtheory
 lin3e538_size lin3e39_inst lin3e40_w4 lin3s7_blk lin3e567_class lin3e567_size lin3e567_residue lin3e511_top lin3e537_test lin3e39_ncfz lin3e40_x
 lin3e516_unit lin3e516_checkwin lin3e40_lvg lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Theorem walk_amount ka d b0 j : (8<=d /\ b0<=d /\ 4*j<=d)%nat ->
 (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b0 j-1)%nat in
 exists x:N, 15*Z.of_N x=walkLow d b0 j+p4 ka*walkHigh d b0 j /\
 4*Z.of_N x+20<p4 h /\ (x mod 16=8)%N /\ okW (lowW x h).
Proof.
 intros J K D. destruct (walk_shape d b0 j) as [A B]. destruct (walk_size d b0 j) as [B0 U].
 destruct (marker_number 9 13 64600 320000 (localSpan d) ka (walkWidth d b0 j) (walkScale d b0 j) eq_refl
   ltac:(clear - J D;unfold localSpan,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia) (walk_room d b0 j J) A B ltac:(lia)) as (x & E & X & M & O).
 exists x. exact (conj E (conj X (conj (M 2%nat ltac:(unfold localSpan;lia)) O))).
Qed.
Theorem walk_ready ka a b j :
 let d:=(2+2*a)%nat in
 (8<=d /\ b<=d /\ 4*j<=d)%nat -> (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b j-1)%nat in
 LvG ucb3 (Pnx (upstairs ka)) h (diagonalAge ka a b j mod mZ h)
  (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka).
Proof.
 intros d R K D h. destruct (walk_amount ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (U:(2*S h<=P0K ka /\ ka+2+5<=h)%nat).
 { pose proof (pK_big ka ltac:(lia)). clear - H R K D. unfold h,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,localSpan,pK in *. lia. }
 rewrite (walk_residue ka a b j h x K (proj1 U) A). destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 exact (mark_ready _ _ ka 2 h x (lamT 2) (kapT ka 2) marks_cb3 HC (lamT_ge 2) ltac:(lia) U X F O).
Qed.
Theorem diagonal_tests k a b j :
 let d:=(2+2*a)%nat in let v:=diagonalAge k a b j in
 (60<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 destruct (le_dec (k+10) (41+16*a)) as [L|L].
 - exact (lin3e522_pattern.class_tests (k:=kapT k 2) P v
     (lvg4_K k ltac:(lia)) B (fourth_late k a b j K L)).
 - set (h:=(k+walkWidth d b j-1)%nat).
   exact (lin3e522_pattern.class_tests (k:=kapT k 2) P v
     (walk_ready k a b j J K ltac:(unfold localSpan;lia)) B eq_refl).
Qed.
End lin3e567_tests.

Module lin3e567_age.
Import lin3e257_exit lin3e530_ledger lin3e27_geo lin3e39_inst lin3e39_link lin3e549_four lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT.
Local Transparent exitR.
Lemma read_marker l c r u j :
 2<=l -> (j<=u)%nat ->
 passAt l c r u j=Nat.iter j (reG l c) (inputAt l c r (u-j)).
Proof.
 intros L. revert u. induction j as [|j IH];intros u J.
 - rewrite Nat.sub_0_r. change (passAt l c r u 0=inputAt l c r u). unfold passAt,exitR.
   change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
   apply exact_quotient;[lia|]. unfold vL. ring.
 - destruct u as [|u];[lia|].
   rewrite (next_marker l c r L u j ltac:(lia)),IH by lia. reflexivity.
Qed.
Definition thirdMarker k h j := exitR (lamT 2) (kapT k 2) (thirdValue k h) j.
End lin3e567_age.

Module lin3e567_order.
Import lin3e257_exit lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Transparent exitR.
Lemma marker_zero l c r : 2<=l -> exitR l c r 0=r.
Proof.
 intro L. unfold exitR. change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
 apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
End lin3e567_order.

Module lin3e573_order.
Import lin3e41_tow lin3e530_ledger lin3e570_row lin3e27_geo lin3e523_paid lin3e524_update lin3e555_order.
Local Open Scope nat_scope.
Definition valueAt d r := passAt (dlam d) (dkap d) r.
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma mass_mark d r h j :
 LvD d -> j<=h ->
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof.
 intros D J. unfold capital,valueAt,passAt,inputAt,gainAt.
 rewrite exit_mass,scaled_mass by (exact (proj1 (proj2 D)) || lia). ring.
Qed.
Theorem mark_order d r u j v m :
 LvD d -> (0<=capital d r)%Z -> j<=u -> m<=v -> u<=v -> j<=m ->
 (valueAt d r u j<=valueAt d r v m)%Z.
Proof.
 intros D B J M H A. pose proof (proj1 (proj2 D)) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (gain_order (dlam d) u j v m L J M H A)) as E.
 rewrite <-(mass_mark d r u j D J),<-(mass_mark d r v m D M) in E.
 unfold capital,vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (dlam d-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma row_order d r u v :
 LvD d -> (0<=capital d r)%Z -> u<=v -> (rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros D B H. apply mark_order;try assumption;
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)|apply Nat.div_le_mono];lia.
Qed.
End lin3e573_order.

Module lin3e573_land.
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_block lin3e391_narrow lin3e573_order lin3e93_sweep.
Local Open Scope nat_scope.
Definition hitAt d r u :=
 hitValue (dP d) (rowPrice d r (u+3)) (Z.of_N (feeAt d r u)).
Lemma row_hit d r u :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 (0<=hitAt d r u /\ 4*hitAt d r u<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. pose proof (proj1 (proj1 (F (S u) ltac:(lia)))) as D.
 destruct (price_bounds _ _ _ (F (S u) ltac:(lia))) as [Y _].
 destruct (price_bounds _ _ _ (F (S (S u)) ltac:(lia))) as [A C].
 pose proof (proj2 (price_bounds _ _ _ (F (u+3) ltac:(lia)))) as X.
 exact (narrow_value d (rowPrice d r (S u)) (rowPrice d r (S (S u))) (rowPrice d r (u+3))
    D R (conj Y (row_order d r (S u) (u+3) D B ltac:(lia))) A C X).
Qed.
End lin3e573_land.

Module lin3e572_step.
Import lin3e20_zone lin3e41_tow lin3e566_weight lin3e27_geo lin3e39_inst.
Local Open Scope nat_scope.
Definition nextRow d f :=
 dP f=Pnx (dP d) /\ dlam f=lamNext (dlam d) /\ dkap f=kapLv (dlam d) (dkap d) (dP d).
Definition nextBase d r := childStart (dP d) (dlam d) (dkap d) r.
End lin3e572_step.

Module lin3e572_depth.
Import lin3e41_tow.
Local Open Scope nat_scope.
Record rowData := rowDataOf { desc : ldat; base : Z; limit : nat; height : nat }.
End lin3e572_depth.

Module lin3e583_chain.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e571_last lin3e582_flow lin3e583_pass lin3e583_lift
 lin3e583_block.
Local Open Scope nat_scope.
Lemma route_one d r h z t a p b e v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) 4 a p z b e w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. destruct (row_up d r h R F) as (Od & G & Q & K & E). unfold overRow in *. rewrite <-Q in V. rewrite E,<-K.
 exact (route_four d r _ _ z a p t b e v R Od G T V).
Qed.
Theorem route_chain d r h q z t a p b e v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActions (Pnx (dP d)) (childClock d r) h q a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) (4*q) a p z b e w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p. induction q as [|q IH];intros h z t a p F T V.
 - destruct V as (-> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & u & W & A).
   destruct (route_one d r h z t a p c j u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (route_join _ _ _ 4 (4*q) _ _ _ c j s _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
Lemma upper_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) true p t false e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) true p s false e w /\ List.tl w=v /\ overRow d r (S h) w v.
Proof.
 intros R F T V. destruct (row_up d r h R F) as (Od & G & Q & K & E). unfold overRow in *. rewrite <-Q in V. rewrite E,<-K.
 destruct (route_four_detail d r _ _ z true p t false e v R Od G T V) as (w & s & A & B & C). exists s,w. exact (conj A (conj B C)).
Qed.
Definition routeCovered P f i N h a p z :=
 forall q j t e w, h+q<N -> e+3<=i ->
   routeActions P f h q a p z true j t ->
   routeAt P (f (h+q)) true j t false e w ->
   w<>[] -> lastPrice e w.
Lemma route_next P f i N h a p z q b e w :
 routeCovered P f i N h a p z -> routeActions P f h q a p z b e w ->
 routeCovered P f i N (h+q) b e w.
Proof.
 intros C V m j t g s H B T W U.
 apply (C (q+m) j t g s);[lia|exact B| |rewrite Nat.add_assoc;exact W|exact U].
 exact (route_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ V T).
Qed.
Theorem route_child d r i N M h a p z t :
 RegA (dP d) -> thirdDate M<=N -> (forall l,l<=M -> routePaid d r l) ->
 overRow d r h z t -> routeCovered (dP d) (rowIn d r) i N (thirdDate h) a p z ->
 routeCovered (Pnx (dP d)) (childClock d r) i M h a p t.
Proof.
 intros R H F T C q j u e w L Cap U V W.
 destruct (route_chain d r h q z t a p true j u R (fun l B=>F l ltac:(lia)) T U) as (s & B & D).
 destruct (upper_receipt d r (h+q) s j u e w R (fun l J=>F l ltac:(lia)) D V) as (v & y & A & Y & E & _).
 pose proof (route_next _ _ _ _ _ _ _ _ _ _ _ _ C B) as Z0.
 replace (thirdDate h+4*q) with (thirdDate (h+q)) in Z0 by (unfold thirdDate;lia).
 rewrite <-E in W |- *. apply price_tail;[|exact W].
 exact (Z0 3 j v e y ltac:(unfold thirdDate in *;lia) Cap A Y
    ltac:(intro Q;rewrite Q in W;contradiction)).
Qed.
End lin3e583_chain.

Module lin3e583_five.
Import lin3e540_blocks lin3e536_flow lin3e41_tow lin3e42_fast lin3e288_class lin3e537_cross lin3e521_scale lin3e558_quiet lin3e560_gap lin3e560_bank
 lin3e564_receipt lin3e570_row lin3e570_slots lin3e570_lift lin3e571_last lin3e572_start lin3e552_scan lin3e583_pass lin3e583_chain lin3e583_four.
Local Open Scope nat_scope.
Definition routeStart d r i n p v :=
 narrowSeed (dP d) v /\
 routeCovered (dP d) (rowIn d r) i n 0 false p (singleton (dP d) v).
Lemma observed_token d r p z w :
 RegA (dP d) -> spacing (dP d) p -> present d r 4 z -> LvD d ->
 observed (dP d) (rowIn d r 4) z w ->
 priceField (dvHeight (dP d) p) w -> tl w=[] ->
 exists y,strongPrice (dvHeight (dP d) p) y /\ emptySlots d r 5 (N.of_nat (y-2)) w [].
Proof.
 intros R S0 A D V (m & y & E & B) T.
 assert (F:2*dP d+7<=dvHeight (dP d) p).
 { pose proof (proj1 (proj1 (db_scale _ _ S0))).
   pose proof (proj1 (spacing_step _ _ S0)). lia. }
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y (dvHeight (dP d) p) R (max_width d D) F (proj1 B)) as M.
   unfold stocked. rewrite E. exact M. }
 pose proof (hold_row d r 4 z w (proj1 (proj2 D)) A V H) as P.
 exists y. split;[exact B|]. exact (conj P (conj (row_clock _ _ _ _ _ P (ex_intro _ m E)) T)).
Qed.
Theorem route_five d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=n -> e+3<=i -> routeStart d r i n p v ->
 exists w y,strongPrice e y /\ emptySlots d r 5 (N.of_nat (y-2)) w [] /\
   routeActions P (rowIn d r) 0 5 false p (singleton P v) false e w.
Proof.
 intros P e U R S0 B F L Cap [N C].
 destruct (row_contact d r p v R S0 B N) as (u & H & A & Q).
 destruct (route_first d r p u U R S0 F H Q) as (z & w & W & D & V & O1 & J & T).
 pose proof (row_join P (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W) as Z1.
 pose proof (route_include _ _ _ _ _ _ _ _ _ _ Z1) as Z0.
 pose proof (C 4 (dbHeight P p) z e w ltac:(lia) Cap Z0 V J) as Y.
 destruct (observed_token d r p z w R S0 D (proj1 (proj1 B)) O1 (price_single _ _ Y T) T) as (y & I0 & E).
 exists w,y. split;[exact I0|]. split;[exact E|].
 apply (route_join P (rowIn d r) 0 4 1 _ _ _ _ _ _ _ _ _ Z0).
 exists false,e,w. split;[exact V|]. repeat split;reflexivity.
Qed.
End lin3e583_five.

Module lin3e583_nine.
Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e560_gap
 lin3e570_row lin3e570_slots lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e572_nine lin3e582_flow lin3e583_pass
 lin3e583_lift lin3e583_block lin3e583_four lin3e583_five lin3e93_sweep.
Local Open Scope nat_scope.
Lemma route_narrow d r p y :
 let P:=dP d in let e:=dvHeight P p in let G:=N.of_nat (y-2) in
 RegA P -> spacing P p -> p+6<=PEof P -> strongPrice e y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P e G R S0 B Y [F L].
 destruct (spacing_step P p S0) as (I0 & _ & A).
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P e y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R (A B) ltac:(unfold e;lia) Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nine d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 RegA P -> spacing P p -> p+6<=PEof P -> loneAdmission d r ->
 initialBill d r -> routePaid d r 0 -> 9<=n -> e+3<=i -> routeStart d r i n p v ->
 exists z u,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActions P (rowIn d r) 0 9 false p (singleton P v) false e z.
Proof.
 intros P e R S0 H A F L B Cap T.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_five d r i n p v U R S0 A F ltac:(lia) Cap T) as (w & y & Y & E & W).
 destruct (route_narrow d r p y R S0 H Y L) as [G N].
 destruct (route_four d r 5 _ w false e [] false e _ R eq_refl G E (include_action _ _ _ _ _ _ _ _ (new_single P e _ R N)))
    as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (y-2))). split;[exact N|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (route_join P (rowIn d r) 0 5 4 _ _ _ _ _ _ _ _ _ W V).
Qed.
End lin3e583_nine.

Module lin3e583_depth.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e570_chain
 lin3e572_start lin3e572_step lin3e583_pass lin3e572_depth lin3e583_block lin3e583_chain lin3e583_four lin3e583_five lin3e583_nine.
Local Open Scope nat_scope.
Definition routeGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ initialBill d r /\
 (forall l,l<=m -> routePaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
Definition routePrefix d r p v f s e u m :=
 forall q b g t,q<=m -> routeActions (dP f) (rowIn f s) 0 q false e (singleton (dP f) u) b g t ->
 exists w,routeActions (dP d) (rowIn d r) 0 (thirdDate q) false p (singleton (dP d) v) b g w /\
   overRow d r q w t.
Theorem route_successor d f r i n m p v :
 nextRow d f -> routeGuard d r i n m p -> routeStart d r i n p v ->
 exists u,routeStart f (nextBase d r) i m (dvHeight (dP d) p) u /\
    routePrefix d r p v f (nextBase d r) (dvHeight (dP d) p) u m.
Proof.
 intros (P & L & K) (R & S0 & H & A & F & B & J & Cap) T.
 destruct (route_nine d r i n p v R S0 H A F (B 0 ltac:(lia)) ltac:(unfold thirdDate in J;lia) Cap T)
   as (z & u & N & D & V).
 assert (E:rowIn f (nextBase d r)=childClock d r).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 exists u. split.
 - unfold routeStart. rewrite P,E. split;[exact N|].
   exact (route_child d r i n m 0 false (dvHeight (dP d) p) z _ R J B D
     (route_next _ _ _ _ _ _ _ _ _ _ _ _ (proj2 T) V)).
 - unfold routePrefix. rewrite P,E. intros q b g t U W.
   destruct (route_chain d r 0 q z _ _ _ _ _ _ R (fun l I0=>B l ltac:(lia)) D W) as (w & Y & Z0).
   exists w. split;[|exact Z0].
   exact (route_join _ _ 0 9 (4*q) _ _ _ _ _ _ _ _ _ V Y).
Qed.
Definition routeFrom x i := routeStart (desc x) (base x) i (limit x) (height x).
Definition routeDepth x v q b g t :=
 routeActions (dP (desc x)) (rowIn (desc x) (base x)) 0 q false (height x)
   (singleton (dP (desc x)) v) b g t.
Definition routeLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 routeGuard d (base x) i (limit x) (limit y) (height x).
End lin3e583_depth.

Module lin3e583_link.
(* The same check works for a paid fourth price and for the last,
   potentially higher, price when the row sends one more visit. *)
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e229_hit lin3e271_full lin3e521_scale lin3e565_seed lin3e566_core lin3e570_row lin3e570_slots
 lin3e570_block lin3e573_order lin3e573_land lin3e581_paid lin3e582_route lin3e583_depth.
Local Open Scope nat_scope.
Local Opaque rowPrice rowFund capital.
Definition priceAccepts d r u x :=
 let P:=dP d in let y:=hitY P (rowPrice d r (S u)) (rowPrice d r (S (S u))) x in
 (0<=y)%Z -> accepts P y.

Lemma paid_route d r u :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 priceAccepts d r u (rowPrice d r (u+3)) ->
 route (dP d) (rowPrice d r (u+3)) (feeAt d r u).
Proof.
 intros R B F A. pose proof (row_hit d r u R B F) as T.
 refine (accepted_route _ _ _ T _).
 pose proof (F (S u) ltac:(lia)) as L.
 pose proof (F (S (S u)) ltac:(lia)) as H.
 pose proof (proj1 T) as Pos. unfold hitAt in Pos. unfold feeAt in Pos |- *.
 rewrite (train_price d _ _ (proj1 (proj1 L)) (proj1 (price_bounds _ _ _ L))
   (proj1 (price_bounds _ _ _ H))), (hit_closed _ _ _ _ (proj1 R)) in Pos |- *.
 exact (A Pos).
Qed.

(* The price at date zero covers entry. The block at one starts it, and the
   remaining blocks at five, nine, ... pay for all visits through m. *)
Lemma funded_guard d r i n m p :
 RegA (dP d) -> spacing (dP d) p -> p+6<=PEof (dP d) ->
 thirdDate m<=n -> dvHeight (dP d) p+3<=i ->
 (0<=capital d r)%Z ->
 (forall u,u<thirdDate m -> rowFund d r u) ->
 (forall u,u+3<thirdDate m -> u mod 4=1 ->
    route (dP d) (rowPrice d r (u+3)) (feeAt d r u)) ->
 routeGuard d r i n m p.
Proof.
 intros R S0 H M I B F U. unfold thirdDate in F,U.
 split;[exact R|]. split;[exact S0|]. split;[exact H|]. split;[exact (F 0 ltac:(lia))|].
 split.
 - split;[intros h J;apply F;lia|]. split;[exact (U 1 ltac:(lia) eq_refl)|].
   exact (proj2 (row_hit d r 1 R B (fun h L=>F h ltac:(lia)))).
 - split;[|exact (conj M I)]. intros l L. split.
   + intros u A. apply F. unfold localDate in A. lia.
   + apply U;[unfold localDate;lia|].
     symmetry. apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia.
Qed.

Lemma accepted_guard d r i n m p :
 RegA (dP d) -> spacing (dP d) p -> p+6<=PEof (dP d) ->
 thirdDate m<=n -> dvHeight (dP d) p+3<=i ->
 (0<=capital d r)%Z ->
 (forall u,u<thirdDate m -> rowFund d r u) ->
 (forall u,u+3<thirdDate m -> u mod 4=1 -> priceAccepts d r u (rowPrice d r (u+3))) ->
 routeGuard d r i n m p.
Proof.
 intros R S0 H M I B F A. refine (funded_guard d r i n m p R S0 H M I B F _).
 intros u U J. exact (paid_route d r u R B (fun h L=>F h ltac:(lia)) (A u U J)).
Qed.
End lin3e583_link.

Module lin3e574_hit.
Import lin3e41_fin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highD k := d4K k 0 0 0.
End lin3e574_hit.

Module lin3e567_exact.
Import lin3e39_inst lin3e549_gate lin3e304_many lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT.
Definition fitsThird k h j :=
 priceTest (lamT 2) (threshold k 2) (thirdPrice k h) j.
End lin3e567_exact.

Module lin3e568_cut.
Import lin3e40_w4 lin3e567_exact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition thirdOK k h := fitsThird k h (h/2).
End lin3e568_cut.

Module lin3e572_real.
Import Individual62 lin3e35_kap lin3e437_six lin3e554_source lin3e476_step lin3e559_bill lin3e564_request lin3e565_tail lin3e41_fin lin3e572_step
 lin3e572_depth lin3e513_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition secondData k x := rowDataOf (secondD k) (initialUpper k) x (jump_at k).
Definition thirdData k x := rowDataOf (d4K k 0 0 0)
  (nextBase (secondD k) (initialUpper k)) (thirdLength x) (riseHeight k).
Definition firstSeed k j := rest k 2 (firstToken k j).
End lin3e572_real.

Module lin3e578_four.
Import Individual62 lin3e565_tail lin3e566_law lin3e572_step lin3e572_depth lin3e572_real lin3e267_class lin3e573_guard lin3e574_hit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fourthData k y := rowDataOf (d5K k 0 0 0)
  (nextBase (highD k) (thirdValue k 0)) (thirdLength y) (nextHeight k).
Definition prependRows k x (rows:nat->rowData) l :=
 match l with 0=>secondData k x | 1=>thirdData k x | S (S j)=>rows j end.
End lin3e578_four.

Module lin3e584_row.
Import lin3e42_fast lin3e572_step lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e40_x lin3e39_ncfz.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rowIndex z := S (S z).
Definition rowClass z := match z with O=>ucf3A | S _=>ucb3 end.
Definition profile k z :=
 descriptor k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0.
Lemma profile_zero k : profile k 0=d5K k 0 0 0.
Proof.
 unfold profile,d5K. replace (span k (rowIndex 0)) with (k+11) by (unfold span,rowIndex;lia).
 reflexivity.
Qed.
Lemma profile_next k z : nextRow (profile k z) (profile k (S z)).
Proof. split;[reflexivity|]. split;reflexivity. Qed.
End lin3e584_row.

Module lin3e584_plan.
Import lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e521_scale lin3e566_law lin3e572_depth lin3e578_four lin3e573_guard lin3e574_hit
 lin3e584_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint amount k z :=
 match z with
 | 0=>nextBase (highD k) (thirdValue k 0)
 | S t=>nextBase (profile k t) (amount k t)
 end.
Fixpoint altitude k z :=
 match z with
 | 0=>nextHeight k
 | S t=>dvHeight (dP (profile k t)) (altitude k t)
 end.
Definition visits D q z := Nat.iter (D-z) thirdDate q.
Definition allowance y D q z :=
 match z with 0=>thirdLength y | S _=>visits D q z end.
Definition planned k y D q z :=
 rowDataOf (profile k z) (amount k z) (allowance y D q z) (altitude k z).
Lemma initial_plan k y D q : planned k y D q 0=fourthData k y.
Proof. unfold planned. rewrite profile_zero. reflexivity. Qed.
End lin3e584_plan.

Module lin3e554_actual.
Import lin3e530_ledger lin3e525_tick lin3e39_inst lin3e20_zone lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e552_start lin3e554_source lin3e503_direct
 lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lam3 kap3K inputAt.
Definition secondBill ka r rs (a:option N) :=
 (forall i j k,budgeted (d3K ka i j k) r rs) /\
 match a with
 | Some _ => merge_test (upstairs ka) (D03K ka) (lastPaid (upstairs ka) r rs)
 | None => True end.
Definition secondTests ka u := upperTests ka u /\ (u mod 2=0 -> mergeUpper ka u).
Lemma bill_equiv ka u a :
 4<=ka -> spare a=u mod 2 ->
 (secondBill ka (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) a <->
 secondTests ka u).
Proof.
 intros K E. assert (P:4<=upstairs ka) by (unfold upstairs,Pnx;lia).
 unfold secondBill,secondTests.
 rewrite <-scan_tests. rewrite <-upper_merge_test.
 split.
 - intros [H B]. split;[exact (proj2 (proj2 (H 0 0 0)))|].
   intro M. destruct a;[exact B|cbn [spare] in E;lia].
 - intros [H B]. split.
   + intros i j k. exact (conj (lvg3_T ka ltac:(lia)) (conj P H)).
   + destruct a;[apply B;exact (eq_sym E)|exact I].
Qed.
End lin3e554_actual.

Module lin3e555_price.
Import lin3e27_geo lin3e39_inst lin3e304_many lin3e40_l3 lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Lemma level_threshold ka :
 vL lam3 (kap3K ka) (M3K ka+1)=threshold ka 1.
Proof. rewrite lam3_T,kap3K_T. reflexivity. Qed.
End lin3e555_price.

Module lin3e594_prefix.
Import lin3e11_inv lin3e41_tow lin3e530_ledger.
Local Open Scope nat_scope.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
End lin3e594_prefix.

Module lin3e594_pass.
Import lin3e15_ucls lin3e41_tow lin3e573_order.
Local Open Scope nat_scope.
Definition paidSteps d r u j :=
 forall i,i<j -> let x:=valueAt d r u i in
 (0<=x)%Z /\ LandG (dcl d) (dP d) (Z.to_N x).
End lin3e594_pass.

Module lin3e659_bound.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find.
Local Open Scope nat_scope.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
End lin3e659_bound.

Module lin3e661_place.
Import lin3e41_tow lin3e34_tr lin3e573_order lin3e525_tick lin3e227_upper.
Local Open Scope nat_scope.
Definition installed d r u j :=
 let P:=dP d in let x:=valueAt d r u j in
 lvOf P (map (valueAt d r u) (seq 0 j),sixGap P,Some (Z.to_N (x-tollL P)),None).
End lin3e661_place.

Module lin3e664_solid.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order
 lin3e594_prefix lin3e594_pass lin3e544_head lin3e94_trunc.
Local Open Scope nat_scope.
Definition intact d r u j := solid (dP d) (saved d r u j).
Lemma take_intact d r u m j :
 j<=m -> intact d r u m ->
 intact d r u j /\ firstn j (passGaps d r u m)=passGaps d r u j.
Proof.
 intros J X. assert (E:firstn j (saved d r u m)=saved d r u j).
 { unfold saved,ledger. rewrite firstn_map,firstn_seq94 by exact J. reflexivity. }
 split.
 - unfold intact,solid in *. rewrite <-E. rewrite <-(firstn_skipn j _) in X.
   exact (proj1 (proj1 (Forall_app _ _ _) X)).
 - unfold passGaps,gapsOf. rewrite firstn_map,E. reflexivity.
Qed.
Lemma solid_gaps d r u j :
 LvD d -> intact d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros _ W. exact (lin3e525_pass.gap_data _ _ W).
Qed.
Lemma solid_record d r u j :
 LvD d -> intact d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (solid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
Theorem solid_pass d r u j :
 LvD d -> intact d r u j -> j<=u -> paidSteps d r u j ->
 CrossG (dcl d) (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. split;[exact (proj2 (solid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (solid_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.
End lin3e664_solid.

Module lin3e664_prefix.
Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e544_head
 lin3e653_find lin3e659_bound lin3e316_wide lin3e38_sz lin3e577_tick lin3e40_cross lin3e227_upper lin3e661_place lin3e664_solid lin3e567_order.
Local Open Scope nat_scope.
Definition viable d r :=
 LvD d /\ RegSz (dP d) /\ (0<=capital d r /\ dlo d<=r)%Z.
Lemma usable d r u :
 let h:=wideMarker d r u in
 viable d r -> h<=u/2 /\ intact d r (S u) h /\
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
Proof.
 intros h (D & A & B & R).
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 fold (wideMarker d r u) in J,G. fold h in J,G.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (mark_order d r 0 0 u i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ R V). }
 split;[exact J|]. split;[|exact Offer].
 unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (proj2 (proj2 (wide_bounds _ A))).
 pose proof (Offer i ltac:(lia)) as L. unfold valueAt in L. lia.
Qed.
Definition permit d r u :=
 forall i,i<wideMarker d r u -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Theorem place_again d r u m :
 let h:=wideMarker d r u in let P:=dP d in
 viable d r -> permit d r u -> intact d r u m -> h<=m ->
 (tollL P<=valueAt d r u h)%Z ->
 intact d r (S u) h /\
 goesUp P (rowIn d r u) [(firstn h (passGaps d r u m),None,None)] [installed d r u h].
Proof.
 intros h P V Test Old B Pay.
 destruct (usable _ _ u V) as (J & New & L). fold h in J,New,L.
 split;[exact New|]. destruct (take_intact _ _ _ _ _ B Old) as [R E].
 rewrite E. intro X. pose proof (Nat.Div0.mul_div_le u 2).
 destruct V as (D & A & _).
 assert (Steps:paidSteps d r u h).
 { intros i I. split;[|exact (Test _ I)].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i I))). }
 pose proof (solid_pass d r u h D R ltac:(lia) Steps) as Cross.
 destruct (solid_record d r u h D R ltac:(lia)) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e664_prefix.

Module lin3e318_ratio.
Import lin3e9_unit lin3e38_sz lin3e38_lvk lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_ratio P :
 RegSz P ->
 let M:=(4^Z.of_nat P-(12*Z.of_nat P+16))/4 in
 0<=M /\ M<=AP P /\ AP P<tollL P /\ tollL P<=50*M.
Proof.
 intros R M. pose proof (proj1 R) as H.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 pose proof (L_A P R). unfold M,tollL. rewrite (AP_R P R),(UK_R P R). lia.
Qed.
End lin3e318_ratio.

Module lin3e318_three.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e39_inst lin3e227_upper lin3e305_room lin3e318_ratio.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rapid d :=
 16<=dlam d /\ 0<=dkap d /\ 0<=dM d /\ dM d<=AP (dP d) /\
 AP (dP d)<tollL (dP d) /\ tollL (dP d)<=50*dM d.
Lemma middle_rapid ka a b c : (3<=ka)%nat -> rapid (d3K ka a b c).
Proof.
 intro H. split;[change (16<=lamT 1);vm_compute;discriminate|].
 exact (conj (kap_all ka 1 H) (toll_ratio _ (regPL ka 2 H))).
Qed.
End lin3e318_three.

Module lin3e323_land.
Import lin3e15_cross lin3e15_ucls lin3e41_tow lin3e38_lvl lin3e9_unit lin3e15_inst lin3e40_lvg lin3e38_sz lin3e316_wide lin3e255_tick lin3e38_win lin3e38_k2
 lin3e39_inst lin3e257_measured lin3e258_scale lin3e318_ratio.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bottom_ledger ka v : (3<=ka)%nat ->
 let d:=lowD ka v in let P:=dP d in
 LvD d /\ fixedClass d /\ dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros K d P.
 assert (R:RegSz P) by exact (regPL ka 1 K).
 destruct (wide_bounds _ R) as (A & B & H).
 split;[exact (root_ok ka (ka+5) (ka+6) v K)|].
 split;[exact (hres2_K ka K)|].
 split;[exact (proj1 (proj2 (toll_ratio P R)))|].
 split;[|intros r W;lia].
 intros r E [L U].
 change (Z.of_N (RloG ucfz P)<=r) in L.
 refine (WokG_land ucfz P (ka+5) (c2K ka) _ (wok2_generic _ _ _ (wok2_K ka K)) _ _).
 - rewrite Z2N.id by lia. exact E.
 - unfold RangeZG. rewrite Z2N.id by lia.
   change (uD ucfz) with 4. change (Z.of_N (ub ucfz)) with 3. lia.
Qed.
End lin3e323_land.

Module lin3e579_speed.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition speed i := (8*2^i)%nat.
Lemma scale_fours i : (4^Z.of_nat (speed i) | lamT i).
Proof.
 induction i as [|i IH].
 - exists 1042441. reflexivity.
 - rewrite lamT_S. destruct IH as [q Q].
   replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
   rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*muL (lamT i))^2). unfold lamNext. rewrite Q. ring.
Qed.
Lemma scale_even i : Z.Even (lamT i).
Proof.
 destruct (scale_fours i) as [q E]. assert (H:(1<=speed i)%nat).
 { pose proof (Nat.pow_nonzero 2 i ltac:(lia)). unfold speed. lia. }
 exists (q*2*4^(Z.of_nat (speed i)-1)).
 rewrite E. replace (Z.of_nat (speed i)) with (Z.succ (Z.of_nat (speed i)-1)) at 1 by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma scale_age i t h r :
 (S h<=speed i*t)%nat -> (lamT i^Z.of_nat t*r) mod mZ h=0.
Proof.
 intro H. destruct (scale_fours i) as [q E].
 apply Z.mod_divide;[pose proof (mZ_pos h);lia|].
 exists (q^Z.of_nat t*r*4^(Z.of_nat (speed i*t)-Z.of_nat (S h))).
 unfold mZ. rewrite E,Z.pow_mul_l,<-Z.pow_mul_r,<-Nat2Z.inj_mul by lia.
 rewrite <-(Z.mul_assoc (q^Z.of_nat t*r)),<-Z.pow_add_r by lia.
 replace (Z.of_nat (speed i*t)-Z.of_nat (S h)+Z.of_nat (S h)) with (Z.of_nat (speed i*t)) by lia. ring.
Qed.
End lin3e579_speed.

Module lin3e579_capital.
Import lin3e41_tow lin3e573_order lin3e572_depth lin3e566_weight lin3e583_block lin3e583_depth.
Local Open Scope nat_scope.
Definition cash x := capital (desc x) (base x).
Lemma route_cash I x y :
 routeLink I x y -> 1<=limit y ->
 cash y=childWeight (dP (desc x)) (dlam (desc x)) (cash x).
Proof.
 intros ((P & L & K) & E & _ & R & _ & _ & _ & _ & B & _) U.
 pose proof (route_ready _ _ 0 R (B 0 ltac:(lia)) (B 1 U)) as A.
 pose proof (start_mass _ _ A) as H.
 rewrite (start_payment _ _ A) in H.
 unfold cash,capital. rewrite E,L,K. exact H.
Qed.
End lin3e579_capital.

Module lin3e586_gain.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition ceiling P := (4^Z.of_nat P-(12*Z.of_nat P+16))/4.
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
End lin3e586_gain.

Module lin3e586_orbit.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e15_ucls lin3e267_class lin3e38_lvl lin3e20_zone lin3e566_law lin3e572_depth lin3e579_capital lin3e583_depth
 lin3e566_weight lin3e584_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Record account := accountOf { sizeR : nat; scaleR : Z; offsetR : Z; totalR : Z }.
Definition advanceRow a :=
 let p:=sizeR a in let l:=scaleR a in
 accountOf (Pnx p) (lamNext l) (kapLv l (offsetR a) p)
    (childWeight p l (totalR a)).
Definition firstAccount k :=
 accountOf (PL k 4) (lamT 3) (kapT k 3) (childWeight (PL k 3) (lamT 2) (thirdBase k)).
Definition accountAt k z := Nat.iter z advanceRow (firstAccount k).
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

Module lin3e598_upper.
Import lin3e27_geo lin3e302_positive lin3e305_room lin3e566_weight lin3e547_product lin3e549_second lin3e566_law.
Local Open Scope Z_scope.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT row_scale basePrice startMass lin3e39_inst.lam3 thirdBase.
Lemma child_positive P l V : 2<=l -> 0<V -> 0<childWeight P l V.
Proof.
 intros L B. unfold childWeight. apply Z.mul_pos_pos;[apply factor_pos;lia|].
 apply Z.mul_pos_pos;[unfold muL;lia|]. apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;lia|exact B].
Qed.
Local Transparent thirdBase.
End lin3e598_upper.

Module lin3e657_gap.
Import lin3e41_tow lin3e573_order lin3e9_unit.
Local Open Scope nat_scope.
Local Opaque valueAt KR.
Definition gapAt d r u i := Z.to_N (KR (dP d)+4-3*valueAt d r (u-1) i).
End lin3e657_gap.

Module lin3e672_lean.
Import lin3e41_tow lin3e594_prefix lin3e227_upper lin3e573_order lin3e108_l1 lin3e103_asc lin3e657_gap lin3e525_tick.
Local Open Scope nat_scope.
Definition afterLean d r u h :=
 [(passGaps d r (S u) h++[sixGap (dP d)],@None N,@None N)].
Definition behindLean d r u h K R :=
 let D:=(tollL (dP d)-valueAt d r u h)%Z in
 leanRuns K (dP d-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)) R.
Definition walks P v z R w T :=
 forall X G,AscW P X v G z R (Z.to_N X) w T.
End lin3e672_lean.

Module lin3e622_scan.
Import lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_guard lin3e526_scan lin3e525_tick lin3e530_ledger lin3e570_row lin3e570_block
 lin3e391_narrow lin3e229_hit lin3e573_order.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rowPrice hitY.
Definition initialHit d r :=
 hitY (dP d) (rowIn d r 0) (rowIn d r 1) (rowPrice d r 2).
Lemma scan_second d r :
 (forall h,h<3 -> rowFund d r h) ->
 loneAdmission d (rowIn d r 0) /\ budgeted d (rowIn d r 1) [] /\
 scanned d (rowIn d r 2) [rowIn d r 1] /\
 lastPaid (dP d) (rowIn d r 2) [rowIn d r 1]=rowPrice d r 2.
Proof.
 intros F. pose proof (F 2 ltac:(lia)) as A.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as L.
 assert (Y:rowList d r 2=[rowIn d r 1]).
 { change ([tagged (dlam d) (dkap d) r 2 0]=[rowIn d r 1]).
   rewrite (first_tagged _ _ _ L 1). reflexivity. }
 split;[exact (F 0 ltac:(lia))|]. split;[exact (proj1 (F 1 ltac:(lia)))|].
 rewrite <-Y. destruct (price_position d r 2 L) as [P Q].
 split;[|exact P]. exact (conj (proj1 A) (conj (proj2 A) (eq_trans P (eq_sym Q)))).
Qed.
Local Transparent rowPrice.
Lemma first_hit d r :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,h<3 -> rowFund d r h) ->
 (0<=initialHit d r /\ 4*initialHit d r<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. destruct (scan_second _ _ F) as (A & T & _).
 pose proof (proj1 T) as D. pose proof (proj1 (proj2 D)) as L.
 assert (Z0:forall i,i<=1 -> rowPrice d r i=rowIn d r i).
 { intros i I0. unfold rowIn. unfold rowPrice. rewrite Nat.div_small by lia.
   pose proof (first_tagged _ (dkap d) r L i) as Q. unfold tagged in Q.
   replace (S i-1) with i in Q by lia. exact Q. }
 pose proof (proj1 (price_bounds _ _ _ (F 0 ltac:(lia)))) as Y.
 pose proof (row_order d r 0 2 D B ltac:(lia)) as J.
 pose proof (price_bounds _ _ _ (F 1 ltac:(lia))) as C.
 pose proof (proj2 (price_bounds _ _ _ (F 2 ltac:(lia)))) as W.
 rewrite (Z0 0 ltac:(lia)) in Y,J. rewrite (Z0 1 ltac:(lia)) in C.
 pose proof (narrow_value d _ _ _ D R (conj Y J) (proj1 C) (proj2 C) W) as E.
 rewrite (pair_hit d _ _ _ R A T) in E. exact E.
Qed.
End lin3e622_scan.

Module lin3e665_align.
Import lin3e9_unit lin3e15_ucls lin3e41_tow lin3e573_order lin3e27_geo lin3e555_order.
Local Open Scope nat_scope.
Definition durable d r u :=
 forall v i,u<=v -> i<=u/2 -> (dlo d<=valueAt d r v i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r v i)).
Lemma aged_mark d r v i :
 LvD d -> i<=v ->
 (valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d)%Z.
Proof.
 intros D I.
 assert (E:(capital d (valueAt d r (S v) i)=dlam d*capital d (valueAt d r v i))%Z).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt.
   replace (S v-i) with (S (v-i)) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Local Open Scope Z_scope.
Lemma next_digit l b c m x :
 0<m -> (b+(l-1)*c) mod m=0 -> x mod m=c -> (l*x+b) mod m=c.
Proof.
 intros M F X. apply Z.mod_divide in F;[|lia]. destruct F as [t T].
 replace (l*x+b) with (x+(t+(l-1)*(x/m))*m).
 - rewrite Z.mod_add by lia. exact X.
 - pose proof (Z.div_mod x m ltac:(lia)) as A. rewrite X in A.
   replace ((t+(l-1)*(x/m))*m) with (t*m+(l-1)*(m*(x/m))) by ring.
   rewrite <-T. replace (m*(x/m)) with (x-c) by lia. ring.
Qed.
Local Open Scope nat_scope.
End lin3e665_align.

Module lin3e672_budget.
Import Individual62 lin3e9_unit lin3e9_inv lin3e227_upper lin3e41_tow lin3e573_order lin3e38_sz lin3e664_prefix lin3e665_align lin3e318_three
 lin3e15_ucls lin3e316_wide lin3e108_end lin3e108_tow lin3e15_cross lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque UKg AP valueAt.
Lemma two_landings P :
 RegSz P -> (0<AP P /\ tollL P<=2*AP P)%Z.
Proof.
 intro A. pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold tollL. rewrite (AP_R P A),(UK_R P A). lia.
Qed.
Lemma short_gap d r u h :
 let P:=dP d in let x:=valueAt d r u h in let g:=gapAt d r u h in
 viable d r -> rapid d -> h<u -> (AP P<x<tollL P)%Z ->
 (4096<=g)%N /\ (0<=Z.of_N g-4*(tollL P-x)-12)%Z.
Proof.
 intros P x g [D [A _]] (L & B & _) J X.
 pose proof (proj1 D). fold P in A,H.
 pose proof (two_landings _ A).
 pose proof (aged_mark d r (u-1) h D ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x in E.
 assert (Y:(3*valueAt d r (u-1) h<=x)%Z).
 { destruct (Z_le_dec 0 (valueAt d r (u-1) h));nia. }
 pose proof (KR_R P A) as F. pose proof (AP_R P A) as V.
 pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold g,gapAt. fold P. unfold tollL in X |- *. rewrite (UK_R P A) in X |- *.
 split;lia.
Qed.
Definition leanAt d x K :=
 let P:=dP d in let y:=(x-tollL P+tollL K)%Z in
 1<=K<P /\ dh d<=K /\ (x mod mZ (dh d)=dc d)%Z /\ RangeZG (dcl d) K y.
Lemma lower_landing d x K :
 wide d -> leanAt d x K ->
 let y:=(UKg K-(UKg (dP d)-x))%Z in
 (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Proof.
 intros (_ & _ & _ & Win) (J & L & X & R) y.
 assert (E:y=(x-UKg (dP d)+UKg K)%Z) by (unfold y;lia).
 rewrite E. unfold tollL in R. rewrite <-!UKg_C in R.
 split;[exact (Z.le_trans _ _ _ (N2Z.is_nonneg _) (proj1 R))|].
 exact (landG_down _ _ _ _ _ _ (proj1 J) Win L ltac:(lia) X R).
Qed.
End lin3e672_budget.

Module lin3e675_drop.
Import Individual62 lin3e9_unit lin3e9_inv lin3e227_upper lin3e41_tow lin3e570_row lin3e530_ledger lin3e573_order lin3e664_prefix lin3e318_three
 lin3e594_prefix lin3e664_solid lin3e15_ucls lin3e594_pass lin3e316_wide lin3e108_end lin3e108_tow lin3e657_gap lin3e672_budget lin3e672_lean.
Local Open Scope nat_scope.
Local Opaque UKg AP.
Local Transparent passGaps.
Definition dropAt d x K :=
 let P:=dP d in let y:=(UKg K-(UKg P-x))%Z in
 1<=K<P /\ (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Lemma wide_drop d x K : wide d -> leanAt d x K -> dropAt d x K.
Proof. intros W A. exact (conj (proj1 A) (lower_landing _ _ _ W A)). Qed.
Theorem drop_walk d r u h K R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> rapid d -> h<u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[gapAt d r u h],None,None)] R
    (afterLean d r u h) (behindLean d r u h K R).
Proof.
 intros P x V A J Old Pay B Band X G.
 destruct (short_gap d r u h V A J B) as [H F].
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (gapAt d r u h) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T,F. rewrite L,T in W. fold x in W,F.
 assert (Z0:(0<=x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 specialize (W Z0 Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,behindLean,passGaps,saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3e675_drop.

Module lin3e663_rate.
Import lin3e41_tow lin3e27_geo lin3e39_inst lin3e555_order lin3e573_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition retreat i := match i with 0%nat=>17%nat | S j=>(73*4^j)%nat end.
Lemma retreat_bound i : 4^Z.of_nat (retreat i)<=lamT i.
Proof.
 destruct i as [|i];[vm_compute;discriminate|].
 induction i as [|i IH];[vm_compute;discriminate|].
 replace (retreat (S (S i))) with (retreat (S i)*4)%nat
   by (unfold retreat;rewrite Nat.pow_succ_r';ring).
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. change (Z.of_nat 4) with 4.
 change (lamT (S (S i))) with (lamNext (lamT (S i))).
 set (l:=lamT (S i)) in *.
 transitivity (l^4);[apply Z.pow_le_mono_l;lia|].
 replace (l^4) with ((l*l)^2) by ring. unfold lamNext.
 apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
Lemma step_gain l u h m :
 2<=l -> (m<=h<=u)%nat -> 4^Z.of_nat (h-m)<=l ->
 gainAt l u h<=gainAt l (S u) m.
Proof.
 intros L [M H] G. unfold gainAt.
 replace (S u-m)%nat with (1+(h-m)+(u-h))%nat by lia.
 replace (Z.of_nat h) with (Z.of_nat m+Z.of_nat (h-m)) at 1 by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 rewrite Z.pow_1_r,!Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
 transitivity (4^Z.of_nat (h-m)*l^Z.of_nat (h-m)).
 - rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. unfold muL. lia.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact G].
Qed.
Lemma advance_money d r u h i :
 LvD d -> 0<=capital d r -> dlam d=lamT i -> (h<=u)%nat ->
 valueAt d r u h<=valueAt d r (S u) (h-retreat i).
Proof.
 intros D B E H.
 pose proof (proj1 (proj2 D)) as L.
 assert (T:4^Z.of_nat (h-(h-retreat i))<=dlam d).
 { rewrite E. eapply Z.le_trans;[|exact (retreat_bound i)]. apply Z.pow_le_mono_r;lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (step_gain (dlam d) u h (h-retreat i) L ltac:(lia) T)) as W.
 rewrite <-!mass_mark in W by (exact D || lia).
 unfold capital,vL in W. nia.
Qed.
End lin3e663_rate.

Module lin3e663_drift.
Import lin3e41_tow lin3e39_inst lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound lin3e663_rate.
Local Open Scope nat_scope.
Definition forced d r u :=
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z.
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 forced d r u /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
  as (L & E & Good). fold (wideMarker d r u) in L,E,Good.
 assert (M:wideMarker d r u<=j).
 { destruct (le_dec (wideMarker d r u) j);[assumption|].
   pose proof (Good j ltac:(lia)) as H. apply Z.leb_le in H. lia. }
 split;[|exact M]. unfold forced.
 destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|apply Z.leb_gt;exact E].
Qed.
Theorem next_bar d r u i :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (S u) /\ wideMarker d r (S u)<=wideMarker d r u-retreat i.
Proof.
 intros D B L X.
 pose proof (proj1 (boundary_spec (fun j=>(valueAt d r u j<=?AP (dP d))%Z) (u/2))) as M.
 fold (wideMarker d r u) in M. pose proof (Nat.Div0.mul_div_le u 2).
 apply reached_bar;[pose proof (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia));lia|].
 exact (Z.lt_le_trans _ _ _ X (advance_money d r u (wideMarker d r u) i D B L ltac:(lia))).
Qed.
Theorem drift d r u i t :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (u+t) /\ wideMarker d r (u+t)<=wideMarker d r u-t*retreat i.
Proof.
 intros D B L X. induction t as [|t [F T]].
 - rewrite Nat.add_0_r,Nat.mul_0_l,Nat.sub_0_r. exact (conj X (le_n _)).
 - rewrite Nat.add_succ_r,Nat.mul_succ_l.
   destruct (next_bar _ _ _ _ D B L F) as [G V]. split;[exact G|lia].
Qed.
End lin3e663_drift.

Module lin3e664_head.
Import lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e20_zone lin3e227_upper lin3e664_solid.
Local Open Scope nat_scope.
Definition prefixAt d r u m R w :=
 intact d r u m /\ exists T,
 runsZ (dP d) w R=trailRuns (passGaps d r u m) T.
Definition pays d r u := (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z.
End lin3e664_head.

Module lin3e675_turn.
Import Individual62 lin3e227_upper lin3e41_tow lin3e573_order lin3e664_head lin3e659_bound lin3e318_three lin3e663_drift lin3e675_drop.
Local Open Scope nat_scope.
Local Transparent pays.
Definition canTurn d r u :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 pays d r u \/ (forced d r u /\ (x<tollL (dP d))%Z /\ exists K,dropAt d x K).
Lemma turn_forces d r u :
 rapid d -> canTurn d r u -> forced d r u.
Proof.
 intros A [P|[F _]];[|exact F].
 exact (Z.lt_le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 A))))) P).
Qed.
End lin3e675_turn.

Module lin3e652_bound.
Import Individual62 lin3e530_ledger lin3e573_order lin3e41_tow.
Local Open Scope nat_scope.
Lemma adjacent d r u j :
 LvD d -> j<u ->
 (valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j)%Z.
Proof.
 intros D J. pose proof (advance_tagged (dlam d) (dkap d) r (proj1 (proj2 D)) u j J) as H.
 unfold tagged in H. replace (S u-1) with u in H by lia. exact H.
Qed.
End lin3e652_bound.

Module lin3e675_zero.
Import Individual62 lin3e39_inst lin3e41_tow lin3e664_prefix lin3e664_head lin3e665_align lin3e659_bound lin3e318_three lin3e663_rate lin3e663_drift
 lin3e672_budget lin3e675_turn.
Local Open Scope nat_scope.
Local Opaque canTurn.
Local Transparent pays.
Lemma free_zero d r u i :
 viable d r -> dlam d=lamT i -> rapid d -> forced d r u ->
 wideMarker d r u=0 -> pays d r (S u).
Proof.
 intros V L A F E. destruct V as (D & Reg & B & _).
 pose proof (proj2 (next_bar _ _ _ _ D B L F)) as J.
 assert (Z0:wideMarker d r (S u)=0) by lia.
 unfold forced in F. rewrite E in F. unfold pays. rewrite Z0.
 rewrite (aged_mark d r u 0 D ltac:(lia)).
 pose proof (two_landings _ Reg). destruct A as (G & K & _). nia.
Qed.
Definition fitsRow d r u a :=
 let h:=wideMarker d r u in h<a \/ (h<=a /\ pays d r u).
Lemma next_fits d r u i :
 viable d r -> dlam d=lamT i -> rapid d -> forced d r u ->
 fitsRow d r (S u) (wideMarker d r u).
Proof.
 intros V L A F.
 pose proof (proj2 (next_bar _ _ _ _ (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as J.
 assert (Pos:0<retreat i).
 { destruct i as [|i];[exact (Nat.lt_0_succ _)|].
   change (0<73*4^i). apply Nat.mul_pos_pos;[lia|pose proof (Nat.pow_nonzero 4 i ltac:(lia));lia]. }
 unfold fitsRow. destruct (Nat.eq_dec (wideMarker d r u) 0).
 - right. split;[lia|exact (free_zero _ _ _ _ V L A F e)].
 - left. lia.
Qed.
Definition turnWindow d r i u m :=
 forall v,u<=v<m ->
 (v=u \/ (v-u-1)*retreat i<wideMarker d r u) -> canTurn d r v.
Local Transparent canTurn.
Theorem all_turns d r i u m :
 viable d r -> dlam d=lamT i -> rapid d -> turnWindow d r i u m ->
 forall v,u<=v<m -> canTurn d r v.
Proof.
 intros V L A Test v J.
 pose proof (turn_forces _ _ _ A (Test u ltac:(lia) (or_introl eq_refl))) as F.
 destruct (Nat.eq_dec v u) as [E|N];[exact (Test _ J (or_introl E))|].
 set (t:=v-u-1). destruct (lt_dec (t*retreat i) (wideMarker d r u)) as [B|B].
 - exact (Test _ J (or_intror B)).
 - destruct (drift _ _ _ _ t (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [X Y].
   replace v with (S (u+t)) by (unfold t;lia). left.
   exact (free_zero _ _ _ _ V L A X ltac:(lia)).
Qed.
End lin3e675_zero.

Module lin3e675_iterate.
Import Individual62 lin3e39_inst lin3e41_tow lin3e664_prefix lin3e665_align lin3e663_drift.
Local Open Scope nat_scope.
Lemma permit_later d r u i :
 viable d r -> dlam d=lamT i -> forced d r u -> durable d r u ->
 forall v,u<=v -> permit d r v.
Proof.
 intros V L F Long v U j J.
 pose proof (proj2 (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as T.
 replace (u+(v-u)) with v in T by lia.
 pose proof (proj1 (usable d r u V)).
 exact (Long v j U ltac:(lia) (proj2 (proj2 (usable d r v V)) _ J)).
Qed.
End lin3e675_iterate.

Module lin3e716_rear.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e108_end lin3e227_upper lin3e323_base lin3e525_tick lin3e530_ledger lin3e573_order
 lin3e594_prefix lin3e659_bound lin3e661_place lin3e664_solid lin3e672_lean lin3e678_scale.
Local Open Scope nat_scope.
Local Opaque wideMarker valueAt dropScale tollL.
Definition kept d r u m R w B :=
 intact d r u m /\ runsZ (dP d) w R=trailRuns (passGaps d r u m) B.
Definition remainderAt d r u m j B :=
 trailRuns (skipn j (passGaps d r u m)) B.
Lemma cut_kept d r u m R w B j :
 kept d r u m R w B -> j<=m ->
 runsZ (dP d) w R=runsZ (dP d) [(passGaps d r u j,None,None)]
   (remainderAt d r u m j B).
Proof.
 intros [I E] J. unfold remainderAt. rewrite E. cbn [runsZ runsA runsB].
 rewrite <-(proj2 (take_intact _ _ _ _ _ J I)),<-split_trail,firstn_skipn. reflexivity.
Qed.
Definition paidRear d r u h B :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (Z.to_N (valueAt d r u h-tollL P))) B).
Definition leanRear d r u h K B :=
 trailRuns [sixGap (dP d)] (behindLean d r u h K B).
Local Transparent valueAt.
Lemma keep_paid d r u h R :
 intact d r (S u) h ->
 kept d r (S u) h R [installed d r u h] (paidRear d r u h R).
Proof.
 intro I. split;[exact I|]. unfold installed,passGaps,saved,ledger,tagged,paidRear.
 replace (S u-1) with u by lia. cbn [lvOf runsZ]. rewrite split_trail. reflexivity.
Qed.
Lemma keep_lean d r u h K R :
 intact d r (S u) h ->
 kept d r (S u) h (behindLean d r u h K R) (afterLean d r u h)
   (leanRear d r u h K R).
Proof.
 intro I. split;[exact I|]. unfold afterLean. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Definition fall d x := dropScale (dcl d) (UKg (dP d)-x).
Definition putRear d r u m B :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 if Z.leb (tollL (dP d)) x then paidRear d r u h (remainderAt d r u m h B)
 else leanRear d r u h (fall d x) (remainderAt d r u m (S h) B).
End lin3e716_rear.

Module lin3e672_return.
Import lin3e530_ledger lin3e594_prefix lin3e11_inv lin3e657_gap.
Local Open Scope nat_scope.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,ledger,tagged,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
End lin3e672_return.

Module lin3e675_close.
Import Individual62 lin3e34_tr lin3e20_zone lin3e41_tow lin3e570_row lin3e530_ledger lin3e551_read lin3e569_track lin3e664_head lin3e594_prefix
 lin3e664_solid lin3e323_base.
Local Open Scope nat_scope.
Local Transparent passGaps.
Lemma whole_prefix d r u z R :
 present d r u z -> prefixAt d r u (u/2) R z.
Proof.
 intros [B _]. destruct (ledger_shape _ _ _ _ _ _ B) as (G & a & b & t & E & _). subst z.
 split.
 - destruct B as ((rs & G0 & a0 & b0 & t0 & Eq0 & Solid & W & _) & _).
   pose proof (f_equal (@visible) Eq0) as F. rewrite !visible_row in F.
   inversion F as [[Len]]. unfold ledger in Len. rewrite length_map,length_seq in Len.
   change (u/2=length rs) in Len. unfold intact,saved. rewrite Len,<-W. exact Solid.
 - change (exists T,runsZ (dP d) (lvOf (dP d) (saved d r u (u/2),G,a,b)::t) R=
      trailRuns (passGaps d r u (u/2)) T).
   cbn [runsZ lvOf]. rewrite split_trail. eexists. reflexivity.
Qed.
End lin3e675_close.

Module lin3e766_lean.
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3e9_inv
 lin3e227_upper lin3e9_unit lin3e15_ucls lin3e108_tow lin3e108_l1 lin3e672_budget lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Local Opaque tollL KR rowIn AP.
Definition slotChild P x H K R :=
 let D:=(tollL P-x)%Z in
 leanRuns K (P-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N H-4*D-12)) R.
Theorem slot_lean d r u h K R H0 :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> (4096<=H0)%N -> (KR P+tollL P <= Z.of_N H0)%Z -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[H0],None,None)] R
    (afterLean d r u h) (slotChild P x H0 K R).
Proof.
 intros P x V H Bound J Old Pay B Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (H0) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 pose proof (KR_UKg P ltac:(lia)) as Q.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3e766_lean.

Module lin3e670_gap.
Import Individual62 lin3e227_upper lin3e41_tow lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e9_inv lin3e34_tr
 lin3e530_ledger lin3e9_unit lin3e11_inv lin3e32_lv2 lin3e8_arith lin3e15_cross lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque KR.
Lemma empty_stock d G b rs t :
 let P:=dP d in
 LvD d -> stocked P (dM d) (lvOf P (rs,G,None,b)::t) ->
 (4096<=G)%N /\ (KR P+tollL P+4104<=Z.of_N G)%Z.
Proof.
 intros P D H. apply read_stock in H.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & _).
 change (0<=KR P+tollL P)%Z in K.
 destruct b.
 - change (KR P+tollL P+4104<=Z.of_N G)%Z in H. lia.
 - change (B0of P (dM d)<=Z.of_N G)%Z in H.
   unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma cross_extra d r u m G :
 let P:=dP d in let a:=rowIn d r u in let gs:=passGaps d r u m in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) -> (4096<=G)%N ->
 CrossG (dcl d) P a (gs++[G]) /\
 rAt (KR P) a (List.map gz (gs++[G]))=(gz G+4*valueAt d r u m-KR P)%Z /\
 removelast (trR (KR P) a (List.map gz (gs++[G])))=saved d r (S u) (S m).
Proof.
 intros P a gs D I H Pay G0.
 destruct (solid_record d r u m D I H) as [V W]. fold P a gs in V,W.
 destruct (Pay m (le_n _)) as [X Test].
 split.
 - split.
   + apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|].
     constructor;[exact G0|constructor].
   + rewrite map_app. cbn [List.map]. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.trR_split,W,V.
     apply Forall_app. split.
     * rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Pay. lia.
     * constructor;[exact (conj X Test)|constructor].
 - rewrite map_app. cbn [List.map]. rewrite lin3e32_lv2.rAt_snoc,lin3e11_inv.trR_snoc.
   split;[now rewrite V|].
   rewrite lin3e32_lv2.trR_split,W,V. unfold saved,ledger,tagged.
   rewrite seq_S,map_app. replace (S u-1) with u by lia. reflexivity.
Qed.
Local Transparent tollL.
End lin3e670_gap.

Module lin3e766_place.
Import lin3e41_tow lin3e108_end lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean
 lin3e103_asc lin3e9_inv lin3e20_zone lin3e227_upper lin3e9_unit lin3e8_arith lin3e11_inv lin3e40_cross lin3e672_budget lin3e32_lv2 lin3e594_pass
 lin3e664_solid.
Local Open Scope nat_scope.
Local Opaque tollL KR valueAt passGaps rowIn.
Definition crossed P x G :=
 let g:=Z.to_N (Z.of_N G-4+4*x-KR P-tollL P) in
 ([Z.to_N (KR P+4-3*x);sixGap P],Some g,@None N).
Definition crossedRear P x G T := runsZ P [crossed P x G] T.
Lemma full_record d r u h :
 LvD d -> intact d r u h -> h<=u ->
 trR (KR (dP d)) (rowIn d r u) (map gz (passGaps d r u h)) =
   map (valueAt d r u) (seq 0 h) ++ [valueAt d r u h].
Proof.
 intros D I L. rewrite lin3e32_lv2.trR_split.
 destruct (solid_record d r u h D I L) as [A B]. rewrite A,B. reflexivity.
Qed.
Local Transparent tollL passGaps valueAt.
Lemma slot_walk d r u h G T :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> intact d r u h -> h<=u -> paidSteps d r u (S h) ->
 (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 exists w,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w T /\
 runsZ P w T=trailRuns (passGaps d r (S u) h) (crossedRear P x G T).
Proof.
 intros P x V I L Steps Y Bound.
 destruct V as (D & Sz & _). pose proof (proj1 (lin3e670_gap.cross_extra _ _ _ _ _ D I L Steps Y)) as C.
 pose proof (full_record _ _ _ _ D I L) as Rec. fold P x in Rec.
 pose proof (proj1 (solid_record _ _ _ _ D I L)) as Last. fold P x in Last.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (H:1<=P) by (pose proof (proj1 Sz);unfold P;lia).
 pose proof (proj1 (Steps h (le_n _))) as Pos. fold x in Pos.
 assert (Cost:(0<=tollL P)%Z).
 { assert (E:UKg P=tollL P) by exact (UKg_C P). rewrite <- E. pose proof (AP_UKg P H). pose proof (proj1 (two_landings P Sz)). lia. }
 destruct (crossed P x G) as [[gs a] b] eqn:E.
 exists [(passGaps d r (S u) h++gs,a,b)]. split.
 - unfold crossed in E. injection E as <- <- <-.
   intros X B. apply ascV_W.
   pose proof (ascV_placeG _ _ X _ _ None [] Ok Step ltac:(lia) H C) as A.
   cbv zeta in A. fold P in A. rewrite !map_app in A. cbn [map] in A. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.rAt_snoc,Rec,Last,
      <- (KR_KU P H),map_app in A. cbn [map] in A.
   fold (tollL P) in A. rewrite <-app_assoc in A.
   unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
   unfold gz in A. exact (A ltac:(lia) ltac:(lia)).
 - unfold crossedRear. rewrite E. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_place.

Module lin3e575_mod.
Import lin3e35_kap lin3e508_dist lin3e9_inv Znumtheory lin3e567_size lin3e575_fit lin3e575_scale lin3e93_sweep.
Local Open Scope Z_scope.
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
End lin3e575_mod.

Module lin3e575_gate.
Import lin3e20_zone lin3e481_width lin3e514_deficit lin3e229_hit lin3e531_accept Znumtheory lin3e567_class lin3e575_prices lin3e575_fit lin3e575_words
 lin3e272_gate lin3e575_mod.
Local Open Scope Z_scope.
Local Opaque hitY.
Definition acceptsFrozen n x := exists h,
 frozenGate n h h 0 (Z.to_N x mod 4^N.of_nat (S h))=true.
Theorem frozen_history k a b j x :
 (60<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (fitted_width k (2+2*a) b j K J) as (t & r & w & B & Z0).
 set (h:=(k+r-1)%nat). exists h.
 destruct (frozen_space k t r w K B) as ((L & U & V & _) & G). fold h in L,U,V,G.
 destruct (amount4_fit k t r w K B) as (y & E & A & D).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+r)%nat by (unfold h;lia). exact D. }
 pose proof (mod_price _ _ _ X (lin3e597_res.cross_regular k a b j x h w _ ltac:(lia) U Z0 E) ltac:(lia)) as R.
 destruct (frozen_words k t r w y B E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e575_gate.

Module lin3e768_pass.
Import lin3e257_div.
Local Open Scope nat_scope.
Local Opaque token.
Definition backGap P x g := (Z.to_N (token P x g)-2)%N.
End lin3e768_pass.

Module lin3f57_third.
Import lin3e38_lvl lin3e318_three lin3e39_inst lin3e41_fin lin3e305_room lin3e318_ratio.
Local Open Scope Z_scope.
Lemma third_rapid k : (3<=k)%nat -> rapid (d4K k 0 0 0).
Proof.
 intro H. split;[change (16<=lamT 2);vm_compute;discriminate|].
 exact (conj (kap_all k 2 H) (toll_ratio _ (regPL k 3 H))).
Qed.
End lin3f57_third.

Module lin3e576_gain.
Import lin3e27_geo lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma unused_gain l h j :
 3<=l -> (j<=h)%nat -> gainAt l h j<=l^Z.of_nat (h+j).
Proof.
 intros L J. unfold gainAt.
 replace (Z.of_nat (h+j)) with (2*Z.of_nat j+Z.of_nat (h-j)) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 apply Z.pow_le_mono_l. unfold muL. rewrite Z.pow_2_r. nia.
Qed.
End lin3e576_gain.

Module lin3e445_end.
Import lin3e9_unit lin3e9_inv lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma gap_paid P G x :
 0<=tollL P -> KR P+tollL P+4104<=Z.of_N G -> 0<=x ->
 0<=gz G+4*x-KR P /\ 0<=gz G+4*x-KR P-tollL P.
Proof. unfold gz. intros. lia. Qed.
End lin3e445_end.

Module lin3e716_empty.
Import Individual62 lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e664_solid
 lin3e9_inv lin3e20_zone lin3e34_tr lin3e445_end lin3e9_unit lin3e11_inv lin3e558_quiet lin3e323_base lin3e670_gap lin3e716_rear lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque KR.
Definition extraPay d r u m G :=
 let P:=dP d in Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P).
Definition extraRear d r u m G b R :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (extraPay d r u m G)) (runsB P b R)).
Theorem extra_kept d r u m G b R :
 let P:=dP d in let row:=lvOf P (saved d r u m,G,None,b) in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) ->
 stocked P (dM d) ([row]) -> intact d r (S u) (S m) ->
 exists w, goesUp P (rowIn d r u) ([row]) w /\ kept d r (S u) (S m) R w (extraRear d r u m G b R).
Proof.
 intros P row D I H Pay Stock Next.
 destruct (empty_stock d G b _ _ D Stock) as [L A].
 destruct (cross_extra d r u m G D I H Pay L) as (Run & V & W).
 destruct (Pay m (le_n _)) as [X _].
 destruct D as (Bound & _ & (Ok & Step & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 fold P in A,Pos,V,W,Run. destruct (gap_paid P G _ Pos A X) as [N B].
 exists ((gapsOf P (saved d r (S u) (S m))++[(6*lin3e0_fastphi.LpF P)%N],
    Some (Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P)),b)::[]).
 split.
 - intro Y. pose proof (ascV_placeG _ _ Y _ _ b [] Ok Step ltac:(lia) H0 Run) as Act.
   cbv zeta in Act. rewrite V,W,<-(KR_KU _ H0) in Act. exact (Act N B).
 - split;[exact Next|]. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e716_empty.

Module lin3e669_place.
Import Individual62 lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e661_place
 lin3e664_solid lin3e9_inv.
Local Open Scope nat_scope.
Lemma install_any d r u h :
 let P:=dP d in
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u h ->
 (tollL P<=valueAt d r u h)%Z ->
 goesUp P (rowIn d r u) [(passGaps d r u h,None,None)] [installed d r u h].
Proof.
 intros P D R H Steps Pay X.
 pose proof (solid_pass d r u h D R H Steps) as Cross.
 destruct (solid_record d r u h D R H) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e669_place.

Module lin3e599_lift.
Import lin3e565_seed.
Local Open Scope nat_scope.
Definition parentDate q := thirdDate q+3.
End lin3e599_lift.

Module lin3f68_mark.
Import lin3e41_tow lin3e653_find lin3e659_bound lin3e573_order lin3e9_unit.
Local Open Scope Z_scope.
Lemma marker_pos d r u : (0<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> (0<wideMarker d r u)%nat.
Proof.
 intros U V. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|w];[exfalso|lia].
 destruct E as [E|E];[lia|]. apply Z.leb_gt in E. lia.
Qed.
End lin3f68_mark.

Module lin3i23_rows.
Import lin3e39_inst lin3e311_kappa lin3e550_scale lin3e305_room.
Local Open Scope Z_scope.
Lemma all_constant k i : (4<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (root_constant k K)|exact (next_constant k i ltac:(lia) IH)].
Qed.
End lin3i23_rows.
