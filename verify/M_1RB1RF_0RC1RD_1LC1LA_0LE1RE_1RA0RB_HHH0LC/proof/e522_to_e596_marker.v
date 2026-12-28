(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e306_to_e534_residue e311_to_e525_entry e33_to_e509_amount
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e481_to_e597_fixed e494_to_h10_route e495_to_e498_short e508_to_e510_size
 e516_to_e581_gate e83_to_e105_model e89_to_e493_accept.
From L3 Require lin3e516_digit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e522_origin.
Import lin3e514_deficit lin3e516_value lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition skew ka := -3*Z.of_nat (upstairs ka)-9.
Definition floorPart ka := 6400+p4 ka*32000.
Definition variation ka d := (87+30*p4 ka)*bump d.
End lin3e522_origin.

Module lin3e555_age.
Import lin3e257_exit lin3e530_ledger lin3e27_geo lin3e39_link lin3e39_inst lin3e550_gain lin3e554_source lin3e523_paid lin3e554_guard lin3e511_scale
 lin3e522_origin lin3e508_size lin3e516_value lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Transparent exitR.
Definition ageBase ka t := inputAt lam3 (kap3K ka) (initialUpper ka) t.
Definition ageValue ka t j := Nat.iter j (reG lam3 (kap3K ka)) (ageBase ka t).
Lemma age_mass ka t j :
 vL lam3 (kap3K ka) (ageValue ka t j)=
 muL lam3^Z.of_nat j*(lam3^Z.of_nat t*vL lam3 (kap3K ka) (initialUpper ka)).
Proof.
 induction j as [|j IH].
 - change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (scaled_mass _ _ _ _).
 - change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
   rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma age_at ka u j :
 (j<=u)%nat -> upperValue ka u j=ageValue ka (u-j) j.
Proof.
 intro J. pose proof (proj1 high_scale) as L.
 unfold upperValue,passAt,exitR,inputAt. rewrite scaled_mass.
 replace (muL lam3^Z.of_nat j*(lam3^Z.of_nat u*vL lam3 (kap3K ka) (initialUpper ka)))
   with (vL lam3 (kap3K ka) (ageValue ka (u-j) j)*lam3^Z.of_nat j).
 - rewrite Z.div_mul by (apply Z.pow_nonzero;lia).
   apply exact_quotient;[lia|]. unfold vL. ring.
 - rewrite age_mass. replace (lam3^Z.of_nat u) with
     (lam3^Z.of_nat (u-j)*lam3^Z.of_nat j) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   ring.
Qed.
Lemma weight_shift d :
 (1<=d)%nat -> weight (d+2) (d+2-1)=lam3*weight d (d-1).
Proof.
 intro D. unfold lin3h16_e511_scale.weight,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,factorY. rewrite !Nat.sub_0_r.
 replace (d+2-1)%nat with (2+(d-1))%nat by lia.
 replace (5+2*(d+2)-2)%nat with (4+(5+2*d-2))%nat by lia.
 replace (2*(10+4*(d+2))+5)%nat with (16+(2*(10+4*d)+5))%nat by lia.
 rewrite quad_plus, !Nat2Z.inj_add,!Z.pow_add_r by lia.
 replace lam3 with (muL lam2^2*1021^4*p4 16) by reflexivity.
 change (Z.of_nat 2) with 2. change (Z.of_nat 4) with 4. ring.
Qed.
Lemma variation_shift ka t :
 variation ka (2+2*S t)=lam3*variation ka (2+2*t).
Proof.
 unfold variation,bump. replace (2+2*S t)%nat with (2+2*t+2)%nat by lia.
 rewrite weight_shift by lia. ring.
Qed.
End lin3e555_age.

Module lin3e555_class.
Import lin3e27_geo lin3e39_inst lin3e516_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3.
Lemma upper_ticks : odd_at 16 lam3.
Proof. exists 40574743675927641144774706799077740. reflexivity. Qed.
Lemma upper_ages : odd_at 0 (muL lam3).
Proof. exists 697068788526768164716925467960110953636298750. reflexivity. Qed.
End lin3e555_class.

Module lin3e596_base.
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_l3 lin3e223_place lin3e237_amount lin3e238_range lin3e504_hist lin3e504_age lin3e504_band
 lin3e516_origin lin3e546_gate lin3e547_product lin3e549_normal lin3e549_second lin3e550_scale lin3e553_scan lin3e554_source.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K aged lin3h15_e504_hist.due budget3.
Theorem exact_initial k :
 (4<=k)%nat -> initialUpper k=budget3 k (anchor k 2).
Proof.
 intro K. unfold initialUpper. apply recover_price.
 unfold regularPrice. change (lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 rewrite triple_factor by lia. unfold basePrice,startMass,anchor.
 rewrite factor3,aged_mass. pose proof (due_mass k 2 0 K) as D.
 rewrite Nat.add_0_r in D. rewrite D.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. ring.
Qed.
Lemma small_anchor ka : (4<=ka)%nat -> tiny3 ka (anchor ka 2).
Proof.
 intro K. pose proof (kap_positive ka ltac:(lia)) as C.
 destruct (due_band ka 0 K ltac:(lia)) as (L & _). unfold lo2K in L.
 (* before the large numbers of safe_early come into the context: lia reads all of it *)
 assert (V0:1<=vL lam2 (kap2K ka) (due ka 0)) by (unfold vL,lam2;lia).
 assert (Dz:(lam2-1)*due ka 0<=vL lam2 (kap2K ka) (due ka 0)-kap2K ka) by (unfold vL;lia).
 pose proof (safe_early ka 47 K (le_n _)) as S0. unfold rootLimit in S0. cbv zeta in S0.
 change (lin3e259_index.markerAt 2 47) with 24%nat in S0.
 pose proof (aged_mass ka 1 (due ka 2)) as E. rewrite (due_mass ka 2 0 K : vL lam2 (kap2K ka) (due ka 2)=_) in E.
 change (aged ka 1 (due ka 2)) with (anchor ka 2) in E.
 set (W:=vL lam2 (kap2K ka) (due ka 0)) in *. clearbody W.
 change (Z.of_nat 1) with 1 in E. change (Z.of_nat 2) with 2 in E.
 change (Z.of_nat 24) with 24 in S0. change (Z.of_nat 47) with 47 in S0.
 assert (N1:3^240*(muL lam2^1*lam2^2)*lam2^24<=muL lam2^24*lam2^47) by (apply Z.leb_le;vm_compute;reflexivity).
 assert (N2:1<=muL lam2^1*lam2^2) by (apply Z.leb_le;vm_compute;reflexivity).
 assert (N3:0<lam2^24) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (G:3^240*vL lam2 (kap2K ka) (anchor ka 2)<=vL lam2 (kap2K ka) (M2K ka)).
 { apply (Z.mul_le_mono_pos_l _ _ (lam2^24) N3). eapply Z.le_trans;[|exact S0]. rewrite E.
   replace (lam2^24*(3^240*(muL lam2^1*(lam2^2*W)))) with ((3^240*(muL lam2^1*lam2^2)*lam2^24)*W) by ring.
   replace (muL lam2^24*(lam2^47*W)) with ((muL lam2^24*lam2^47)*W) by ring.
   apply Z.mul_le_mono_nonneg_r;[lia|exact N1]. }
 assert (A0:0<=anchor ka 2).
 { assert (Q:W<=vL lam2 (kap2K ka) (anchor ka 2)).
   { rewrite E. replace (muL lam2^1*(lam2^2*W)) with ((muL lam2^1*lam2^2)*W) by ring.
     rewrite <-(Z.mul_1_l W) at 1. apply Z.mul_le_mono_nonneg_r;[lia|exact N2]. }
   clear - Q Dz L. unfold vL in Q. assert (P0:0<=(lam2-1)*anchor ka 2) by (assert (0<=(lam2-1)*due ka 0) by (apply Z.mul_nonneg_nonneg;[unfold lam2|];lia);lia).
   unfold lam2 in P0. clear - P0. lia. }
 split;[exact A0|]. split;[exact C|].
 apply (room_tiny lam2 _ _ _ (M2K ka) eq_refl A0 C);[|exact G].
 unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
 clear. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
Qed.
Theorem initial_band ka : (4<=ka)%nat ->
 lo3K ka<=initialUpper ka<=M3K ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof.
 intro K. rewrite exact_initial by exact K.
 exact (third_range ka _ ltac:(lia) (small_anchor ka K)).
Qed.
End lin3e596_base.

Module lin3e596_digit.
Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e83_law lin3e92_crossz lin3e238_range lin3e504_hist lin3e504_age
 lin3e511_scale lin3e511_rem lin3e512_range lin3e516_order lin3e516_origin lin3e516_digit lin3e554_source lin3e555_age lin3e9_inv lin3e39_link
 lin3e555_class lin3e596_base lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K lin3h15_e504_hist.due.
Lemma root_digit ka : (4<=ka)%nat -> odd_at 25 (15*vL lam2 (kap2K ka) (due ka 0)).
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
Lemma root_date_digit ka d : (4<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (due ka d)).
Proof.
 intro K. induction d as [|d IH];[exact (root_digit ka K)|].
 replace (25+8*S d)%nat with (8+(25+8*d))%nat by lia.
 rewrite due_step by lia.
 change (lam2*due ka d+kap2K ka) with (scG lam2 (kap2K ka) (due ka d)).
 rewrite vL_scG. rewrite (Z.mul_comm lam2),Z.mul_assoc,Z.mul_comm.
 apply odd_times;[exists 521220;reflexivity|exact IH].
Qed.
Lemma root_anchor_digit ka d : (4<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (anchor ka d)).
Proof.
 intro K. unfold anchor. generalize (d-1)%nat. intro j.
 induction j as [|j IH].
 - exact (root_date_digit ka d K).
 - rewrite age_more,age_law. rewrite (Z.mul_comm (muL lam2)),Z.mul_assoc,Z.mul_comm.
   apply odd_unit;[exists 136634826750;reflexivity|exact IH].
Qed.
Lemma initial_digit ka t :
 (4<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageBase ka t)).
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
 (4<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageValue ka t j)).
Proof.
 intro K. induction j as [|j IH];[exact (initial_digit ka t K)|].
 change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
 rewrite vL_reG. rewrite (Z.mul_comm (muL lam3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_unit _ _ _ upper_ages IH).
Qed.
Theorem regular_class_iff ka t j :
 (4<=ka)%nat ->
 (ageValue ka t j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*t)%nat).
Proof.
 intro K. unfold c3h,c3K.
 rewrite (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime).
 unfold mZ. rewrite <-p4_eq,(odd_width _ _ _ (regular_digit ka t j K)). lia.
Qed.
End lin3e596_digit.

Module lin3e555_pair.
Import lin3e27_geo lin3e39_link lin3e39_inst lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma tick_algebra s f a l k x m u v :
 15*(s-x)=f+a+u*m -> 15*vL l k x= -(l-1)*a+v*m ->
 15*(s-scG l k x)=f+l*a+(u-v)*m /\
 15*vL l k (scG l k x)= -(l-1)*(l*a)+l*v*m.
Proof.
 intros E V. split.
 - replace (15*(s-scG l k x)) with (15*(s-x)-15*vL l k x) by (unfold scG,vL;ring).
   rewrite E,V. ring.
 - rewrite vL_scG. replace (15*(l*vL l k x)) with (l*(15*vL l k x)) by ring.
   rewrite V. ring.
Qed.
End lin3e555_pair.

Module lin3e596_variation.
Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e223_place lin3e237_amount lin3e238_range lin3e511_scale lin3e511_rem lin3e516_origin
 lin3e555_age lin3e9_inv lin3e596_base lin3e20_zone lin3e493_match lin3e511_price lin3e514_deficit lin3e516_value lin3e522_origin lin3e522_turn
 lin3e555_pair lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K budget3.
Lemma budget_variation ka d h : (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*(skew ka-budget3 ka (anchor ka d))=floorPart ka+variation ka d+z*mZ h.
Proof.
 intros K W. unfold skew. rewrite (triple_shift ka _ ltac:(lia)),cost_const by lia.
 set (P:=upperP ka). set (u:=anchor ka d). set (a:=4^Z.of_nat P).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 unfold lin3h16_e511_rem.comp in B. pose proof (adjust u (kap2K ka) (lift3 0) (fixedFee ka) (Z.of_nat P) (p4 ka) (weight d (d-1)) (p4 (S h)) b c B C eq_refl (upper_level ka ltac:(lia))) as E.
 fold P in E. fold boost in E. fold (bump d) in E. fold (smallPart d) (highPart d) in E.
 destruct (lift_zero a) as [z Z0].
 assert (T:(S h<=P)%nat) by (unfold P,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 rewrite (p4_eq (S h)) in E.
 change (Z.of_nat (upstairs ka)) with (Z.of_nat (4*P+8)).
 replace (Z.of_nat (4*P+8)) with (4*Z.of_nat P+8) by lia.
 rewrite Z0. exists (-(10*b+lift3 0*((lam2-1)*b+c))+15*q*(64-z*vL lam2 (kap2K ka) u)).
 rewrite Q. fold (mZ h) in E.
 unfold smallPart,highPart in E. unfold floorPart,variation.
 ring_simplify. ring_simplify in E. lia.
Qed.
Lemma budget_velocity ka d h : (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*vL lam3 (kap3K ka) (budget3 ka (anchor ka d))=
  -(lam3-1)*variation ka d+z*mZ h.
Proof.
 intros K W. rewrite triple_factor by lia.
 set (a:=4^Z.of_nat (upperP ka)). set (u:=anchor ka d).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 fold (anchor ka d) in B. fold u in B. rewrite (p4_eq (S h)) in B,C. fold (mZ h) in B,C.
 assert (T:(S h<=upperP ka)%nat) by (unfold upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 destruct (lift_zero a) as [z Z0].
 assert (R:15*vL lam2 (kap2K ka) u=
   -(lam2-1)*comp ka d (d-1)+mZ h*((lam2-1)*b+c)).
 { unfold vL. replace (15*((lam2-1)*u+kap2K ka)) with
     ((lam2-1)*(15*u)+15*kap2K ka) by ring. rewrite B,C. ring. }
 replace (lam3-1) with (weight3*(lam2-1)) by reflexivity.
 exists (weight3*(boost*((lam2-1)*b+c)+15*(lam2-1)*q*z*vL lam2 (kap2K ka) u)).
 rewrite Z0,Q. fold boost.
 replace (variation ka d) with (boost*comp ka d (d-1)) by (unfold variation,bump,lin3h16_e511_rem.comp;ring).
 unfold boost. generalize R. generalize (vL lam2 (kap2K ka) u). generalize (comp ka d (d-1)),(mZ h),(lift3 0),lam2,weight3.
 intros X M L l w V E.
 replace (15*(w*(10+(l-1)*(L+q*M*z))*V)) with
   (w*(10+(l-1)*L)*(15*V)+15*w*(l-1)*q*M*z*V) by ring.
 rewrite E. ring.
Qed.
Lemma initial_pair ka t h :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageBase ka t)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageBase ka t)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction t as [|t IH].
 - destruct (budget_variation ka 2 h K W) as [u E].
   destruct (budget_velocity ka 2 h K W) as [v V].
   exists u,v. cbv zeta. unfold ageBase. rewrite exact_initial by exact K. exact (conj E V).
 - destruct IH as (u & v & E & V). exists (u-v),(lam3*v).
   cbv zeta. rewrite variation_shift. exact (tick_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Lemma regular_pair ka t j h :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=muL lam3^Z.of_nat j*variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageValue ka t j)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageValue ka t j)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (initial_pair ka t h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL lam3*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Theorem regular_residue_at ka t j h x :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=ageSmall (2+2*t) j+p4 ka*ageHigh (2+2*t) j ->
 ageValue ka t j mod mZ h = (-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (regular_pair ka t j h K W) as (u & v & E & _).
 apply (cancel15 _ _ _ u). fold (skew ka).
 replace (15*(skew ka-Z.of_N x-ageValue ka t j)) with
    (15*(skew ka-ageValue ka t j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
End lin3e596_variation.

Module lin3e596_marker.
Import lin3k_phi lin3e39_inst lin3e35_kap lin3e38_lvl lin3e83_law lin3e20_zone lin3e40_l3 lin3e514_deficit lin3e503_direct lin3e15_inst lin3e554_guard
 lin3e511_scale lin3e554_aged lin3e510_size lin3e516_credit lin3e522_turn lin3e522_width lin3e508_dist lin3e516_checkwin lin3e516_unit lin3e92_crossz
 lin3e9_inv lin3e555_age lin3e511_top lin3s7_blk lin3e555_credit lin3e40_lvg lin3e596_variation lin3e596_digit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Theorem marker_amount ka d j : (2<=d /\ j<=d)%nat -> (4<=ka)%nat -> (creditWidth d<=ka)%nat ->
 let h:=ageLength ka d j in
 exists x:N, 15*Z.of_N x=ageSmall d j+p4 ka*ageHigh d j /\
 4*Z.of_N x+20<p4 h /\ (x mod 1024=768)%N /\ okW (lowW x h).
Proof.
 intros J K D. destruct (stretched_shape d j) as [A B]. destruct (stretched_bound d j) as [B0 U].
 destruct (marker_number 7 11 6400 32000 (creditWidth d) ka (ageWidth d j) (stretched d j) eq_refl
   ltac:(clear - J D;unfold creditWidth,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia) (credit_room d j J) A) as (x & E & X & M & O);[|lia|].
 { apply (Z.divide_trans _ (p4 (2+(creditWidth d))));[rewrite (quad_plus 2);apply Z.divide_factor_r|exact B]. }
 exists x. exact (conj E (conj X (conj (M 5%nat ltac:(unfold creditWidth;lia)) O))).
Qed.
Theorem marker_ready ka t j :
 (j<=2+2*t)%nat -> (4<=ka)%nat -> (34+16*t<=ka)%nat ->
 let d:=(2+2*t)%nat in let h:=ageLength ka d j in
 LvG (ucz3 lin3k_phi.pA) (upstairs ka) h (ageValue ka t j mod mZ h)
   lam3 (kap3K ka) (lo3K ka) (M3K ka) false h (D03K ka).
Proof.
 intros R K T d h. destruct (marker_amount ka d j ltac:(unfold d;lia) K ltac:(unfold creditWidth,d;lia)) as (x & A & X & F & O).
 assert (U:(2*S h<=P0K ka /\ ka+1+5<=h)%nat).
 { pose proof (pK_big ka ltac:(lia)). clear - H R K T. unfold h,d,ageLength,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,pK in *. lia. }
 rewrite (regular_residue_at ka t j h x K (proj1 U) A).
 exact (mark_ready _ _ ka 1 h x lam3 (kap3K ka) marks_cz3 ClsOb_cz3 lam3_ge ltac:(lia) U X F O).
Qed.
Theorem marker_at_age ka t j :
 (4<=ka)%nat -> (j<=2+2*t)%nat ->
 let v:=ageValue ka t j in upperBand ka v ->
 lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\ merge_test (upstairs ka) (D03K ka) v.
Proof.
 intros K J v B.
 assert (H:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (le_dec ka (33+16*t)) as [A|A].
 - exact (lin3e522_pattern.class_tests (k:=kap3K ka) _ v
     (lvg3_K ka ltac:(lia)) B (proj2 (regular_class_iff ka t j K) A)).
 - set (h:=ageLength ka (2+2*t) j).
   exact (lin3e522_pattern.class_tests (k:=kap3K ka) _ v
     (marker_ready ka t j J K ltac:(lia)) B eq_refl).
Qed.
Theorem marker_iff ka u j :
 (4<=ka)%nat -> (j<=u/2)%nat ->
 (upperPass ka u j <-> upperBand ka (upperValue ka u j)).
Proof.
 intros K J. split;[intros [B _];exact B|].
 unfold upperPass. pose proof (Nat.Div0.mul_div_le u 2). rewrite age_at by lia.
 intro B. split;[exact B|exact (marker_at_age ka (u-j) j K ltac:(lia) B)].
Qed.
Theorem marker_class ka u j :
 (4<=ka)%nat -> (j<=u)%nat ->
 (upperValue ka u j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*(u-j))%nat).
Proof. intros K J. rewrite age_at by exact J. apply regular_class_iff,K. Qed.
End lin3e596_marker.
