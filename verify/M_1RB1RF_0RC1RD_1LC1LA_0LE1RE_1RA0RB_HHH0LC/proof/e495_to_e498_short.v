(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e516_digit.
From L3 Require Import e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up
 e37_to_e127_toti e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e494_to_h10_route e508_to_e510_size e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.

Module lin3h15_e504_hist.
Import lin3e27_geo lin3e38_k2 lin3e92_inv lin3h05_origin lin3e499_align lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition due ka Q := atDateO irr ka Q.
Lemma due_step ka Q : (3<=ka)%nat ->
 due ka (S Q)=lam2*due ka Q+kap2K ka.
Proof.
 intro K. unfold due,atDateO. destruct (next_date irr Q) as (I & W).
 rewrite I,W. apply row_value;[lia|].
 pose proof origin_range. unfold expOK,indexO,countO. fold lineOg. lia.
Qed.
End Line.
End lin3h15_e504_hist.

Module lin3h15_e504_band.
Import lin3e38_k2 lin3e92_inv lin3e227_relay lin3h05_origin lin3e498_band lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Lemma due_band ka Q :
 (32+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 intros H. pose proof origin_range. unfold due,atDateO,balanceAt,indexO,countO. fold lineOg.
 apply early_band;[lia|unfold expOK;lia|lia].
Qed.
End Line.
End lin3h15_e504_band.

Module lin3e504_band.
Local Open Scope nat_scope.
Notation due_band := (@lin3h15_e504_band.due_band false).
End lin3e504_band.

Module lin3e495_res.
Import lin3e83_law lin3e92_inv lin3e92_crossz lin3e224_class lin3e35_kap lin3e38_k2
 lin3e93_sweep lin3e508_size lin3e9_inv lin3e27_geo lin3e302_slope lin3e302_positive lin3e309_factors.
Local Open Scope Z_scope.
(* Both brackets in pairGain reduce to -1. The token contributes
   -17 and the remaining product gives 1021*267911425 = 273537564925. *)
Lemma upper_mass ka i t m h :
 (3<=ka)%nat -> (2*S h<=P0K ka)%nat -> (i=m+2*(2+t))%nat ->
 (mZ h | 15*vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))+
    (lam2-1)*((87+30*p4 ka)*(273537564925*factorY m (2+t)))).
Proof.
 intros K W E. rewrite factor_balance,(vv_tok ka K) by (unfold expOK;lia).
 replace (15*(magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)))+
          (lam2-1)*((87+30*p4 ka)*(273537564925*factorY m (2+t)))) with
   ((15*priceGain ka+(lam2-1)*273537564925)*Yq ka i (2+t)) by
   (unfold priceGain;rewrite (splitY ka i m (2+t) ltac:(lia) E);ring).
 apply Z.divide_mul_l. rewrite price_factor,base_four by exact K.
 set (x:=base_power ka). apply (Z.divide_trans _ x);[apply mZ_div2;unfold pK;lia|].
 destruct (pair_mod 256 (16*x^4)) as [z Z0]. rewrite Z0.
 exists (255*1021*267911425*(16*z*x^3*((20*x+1)*(480*x^2-1))+
     267911425*(480*x*(20*x+1)-20))).
 unfold lam2,spread,muL. ring.
Qed.
End lin3e495_res.

Module lin3h15_e525_plan.
Import lin3e227_relay lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Section Line.
Context {LINE_ : Line}.
Lemma amount_at ka Q :
 due ka Q=balanceAt ka (12-3*lineOg+8*Q) (1-lineOg+2*Q).
Proof. reflexivity. Qed.
(* At date zero the root has the balance of its opening. *)
Lemma due_zero ka : balanceAt ka (12-3*lineOg) (1-lineOg)=due ka 0.
Proof. rewrite amount_at,!Nat.mul_0_r,!Nat.add_0_r. reflexivity. Qed.
End Line.
End lin3h15_e525_plan.

Module lin3e555_order.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
(* Replacing a plain factor by a marked one never decreases the
   gain. Natural subtraction also covers the truncated initial dates. *)
Lemma gain_order l u j v k :
 2<=l -> (u<=v)%nat -> (j<=k)%nat -> gainAt l u j<=gainAt l v k.
Proof.
 intros L U I. unfold gainAt.
 transitivity (muL l^Z.of_nat j*l^(Z.of_nat (k-j)+Z.of_nat (v-k))).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_r;lia.
 - replace (Z.of_nat k) with (Z.of_nat j+Z.of_nat (k-j)) by lia.
   rewrite !Z.pow_add_r by lia. rewrite Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
End lin3e555_order.

Module lin3h17_e546_gate.
Import lin3e38_fin lin3e27_geo lin3e38_k2 lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque kap2K due.
(* The gain of the price at the date Q, the same for either origin. *)
Notation increase Q := (lin3e555_order.gainAt lam2 Q (Q/2)).
Definition startMass (b:Line) ka := vL lam2 (kap2K ka) (lin3e227_relay.balanceAt ka (12-3*lin3e368_origin.origin b) (1-lin3e368_origin.origin b)).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
Definition rootLimit (b:Line) ka Q := (increase Q*startMass b ka<=limitMass ka)%Z.
End lin3h17_e546_gate.

Module lin3e516_price.
Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e227_upper lin3e42_fast lin3e288_reserve.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> b<=11*4^Z.of_nat P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A U. pose proof (lin3e227_room.merge_cap P b R U) as M.
 pose proof (lin3e227_room.merge_cap P 0 R ltac:(lia)) as M0. pose proof (lin3e297_threshold.merge_floor P 0 R (Z.le_refl _)).
 unfold B0of in M,M0. fold (tollL P) in M,M0. unfold rich in H.
 pose proof (lin3e93_sweep.four_pos P). pose proof (lin3e93_sweep.four_pos (P+P)). rewrite save_form. unfold hold,gz. rewrite !Z2N.id by lia. lia.
Qed.
End lin3e516_price.

Module lin3e549_fee.
Import lin3e39_link lin3e41_tow lin3e237_value lin3e229_hit lin3e230_cost lin3e257_div lin3e271_full lin3e288_reserve lin3e42_fast lin3e34_tr
 lin3e516_price lin3e525_tick lin3e259_origin lin3e288_class.
Local Open Scope Z_scope.
Definition trainAt d x :=
 train_cost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Definition fromRow d x :=
 token (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x).
Definition toRow d x G :=
 further (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x)
   (save (dP d) G (reG (dlam d) (dkap d) x) (rbG (dlam d) (dkap d) x)).
Definition payable4 d x :=
 let l:=dlam d in let k:=dkap d in
 0<=reG l k x /\ 0<=rbG l k x<=dM d /\ 0<=rcG l k x /\ 0<=rdG l k x.
Local Opaque token thirdGap bill.
Lemma train_eq d x :
 LvD d -> payable4 d x ->
 Z.of_N (trainAt d x)=hitCost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Proof. intros D (_ & [B _] & C & _). exact (train_price d _ _ D B C). Qed.
Lemma fromRow_exact d x :
 LvD d -> payable4 d x -> 15*(fromRow d x-6)=income d x.
Proof.
 intros D H. unfold fromRow. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite train_eq by assumption.
 unfold income,EXG,Psi15G,g3G,hitCost. cbv zeta. ring.
Qed.
Local Transparent thirdGap bill.
Lemma toRow_exact d x G :
 LvD d -> RegA (dP d) -> payable4 d x -> rich (dP d) G ->
 15*toRow d x G=15*Z.of_N G+linkPhi d x.
Proof.
 intros D R H T. pose proof H as (A & [B U] & C & X).
 pose proof (max_width d D) as M.
 pose proof (proj2 (exact_fees (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x))) as F.
 unfold toRow,further,thirdGap.
 rewrite save_exact by (try assumption;lia).
 rewrite Z.mul_sub_distr_l,F. unfold bill,price3. rewrite train_eq by assumption.
 unfold linkPhi,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3. cbv zeta. ring.
Qed.
End lin3e549_fee.
