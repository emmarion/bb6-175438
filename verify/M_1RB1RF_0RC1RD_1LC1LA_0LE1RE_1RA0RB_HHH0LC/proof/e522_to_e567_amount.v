(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d31_to_e16_pi d40_to_r20_jumpc e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e235_to_e538_residue
 e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e39_to_e523_paid e39_to_w08_pow e499_to_e512_hit
 e503_to_e537_digit e516_credit_to_credit e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e522_turn.
Import lin3e27_geo lin3e39_link lin3e39_inst lin3e516_value.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Lemma age_algebra s f a l k x m u v :
 15*(s-x)=f+a+u*m -> 15*vL l k x= -(l-1)*a+v*m ->
 15*(s-reG l k x)=f+muL l*a+(u-4*v)*m /\
 15*vL l k (reG l k x)= -(l-1)*(muL l*a)+muL l*v*m.
Proof.
 intros E V. split.
 - replace (15*(s-reG l k x)) with (15*(s-x)-4*(15*vL l k x)) by
      (unfold reG,vL,muL;ring).
   rewrite E,V. unfold muL. ring.
 - rewrite vL_reG. replace (15*(muL l*vL l k x)) with (muL l*(15*vL l k x)) by ring.
   rewrite V. ring.
Qed.
Definition stretched d j := muL lam3^Z.of_nat j*bump d.
Definition ageSmall d j := 6400+87*stretched d j.
Definition ageHigh d j := 32000+30*stretched d j.
End lin3e522_turn.

Module lin3e522_width.
Import lin3e27_geo lin3e508_dist lin3e511_scale lin3e39_inst lin3e516_value lin3e516_credit lin3e93_sweep lin3e522_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Definition ageWidth d j := (reach_width d+75*j)%nat.
Definition ageLength ka d j := (ka+ageWidth d j-1)%nat.
Lemma stretched_shape d j : (15|stretched d j) /\ (p4 (spanT d)|stretched d j).
Proof.
 destruct (weight_shape d (d-1)) as [[a E] [b F]].
 unfold stretched,bump. split.
 - exists (muL lam3^Z.of_nat j*boost*a). rewrite E. ring.
 - exists (muL lam3^Z.of_nat j*boost*b). rewrite F. ring.
Qed.
Lemma stretched_bound d j :
 1<=stretched d j /\ 65536*stretched d j<=p4 (ageWidth d j).
Proof.
 assert (L:1<=muL lam3 /\ muL lam3<=p4 75) by (vm_compute;split;discriminate).
 induction j as [|j [B U]].
 - unfold stretched,ageWidth. rewrite Nat.mul_0_r,Nat.add_0_r.
   change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l. apply bump_bound.
 - replace (ageWidth d (S j)) with (75+ageWidth d j)%nat by (unfold ageWidth;lia).
   rewrite quad_plus.
   replace (stretched d (S j)) with (muL lam3*stretched d j)
    by (unfold stretched;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   split;[nia|]. replace (65536*(muL lam3*stretched d j)) with (muL lam3*(65536*stretched d j)) by ring.
   apply Z.mul_le_mono_nonneg;lia.
Qed.
End lin3e522_width.

Module lin3e538_credit.
Import lin3e508_dist lin3e503_price lin3e508_bound lin3e510_credit lin3e510_spans lin3s7_blk lin3r20_jumpc lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma unit_credit y : residue15 y 9 64600 ->
 (y mod 16=8)%N /\ solvent y 0 0 8.
Proof.
 intros [z E]. change (p4 9) with 262144 in E.
 assert (D:(y mod 262144=91688)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 262144) with 262144.
   change (Z.of_N 91688) with 91688. pose proof (Z.mod_pos_bound (Z.of_N y) 262144 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 262144 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16384*(y/262144)+5730));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 9)%N with 262144%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Lemma next_credit y t ka r a :
 (9<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 64600 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 16=8)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (unit_credit y (keep15 _ 9 t _ ltac:(lia) X)) as [R0 V].
 split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 8) as [D|D];[exact (V i D)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(9<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 9 e ltac:(lia)) as R. change (p4 9) with 262144 in R.
   apply (large_step y i e 64600);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v Eq]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e538_credit.

Module lin3e538_size.
Import lin3e508_dist lin3e511_scale lin3e39_inst lin3e522_turn lin3e522_width lin3e252_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3
 lin3e252_amount.budget4 lift4 lam3.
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

Module lin3e567_size.
Import lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e522_width lin3e516_credit Znumtheory lin3e538_size lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4
 lamT kapT.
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

Module lin3e567_amount.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3s7_blk lin3e522_width lin3e516_credit Znumtheory lin3e538_size
 lin3e538_credit lin3e567_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
Theorem walk_amount ka d b0 j : (8<=d /\ b0<=d /\ 4*j<=d)%nat ->
 (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b0 j-1)%nat in
 exists x:N, 15*Z.of_N x=walkLow d b0 j+p4 ka*walkHigh d b0 j /\
 4*Z.of_N x+20<p4 h /\ (x mod 16=8)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=localSpan d). set (r:=walkWidth d b0 j).
 assert (T:(20<=t<=ka)%nat) by (unfold t,localSpan in *;lia).
 destruct (walk_shape d b0 j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=25640+64000*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=walkLow d b0 j+p4 ka*walkHigh d b0 j).
 { unfold walkLow,walkHigh,x. rewrite E. ring_simplify. lia. }
 destruct (walk_size d b0 j) as [B U]. fold r in U.
 assert (V:64600<=walkLow d b0 j /\ 32*walkLow d b0 j<=p4 r /\ 320000<=walkHigh d b0 j /\ 32*walkHigh d b0 j<=p4 r).
 { assert (G:33554432<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 13 r ltac:(unfold r,walkWidth,width4,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold walkLow,walkHigh. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by (clear - A H V r x;nia);reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r;lia).
   clear - A H V M. nia.
 - apply (next_credit _ t ka r (walkLow d b0 j));try lia.
   + unfold r,walkWidth,width4,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,localSpan. lia.
   + exact (walk_room d b0 j J).
   + exists (87*b+p4 (ka-t)*walkHigh d b0 j).
     rewrite X,A. unfold walkLow. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold walkLow in N. rewrite E in N. ring_simplify in N. lia.
   + exists (walkHigh d b0 j). rewrite X. exact A.
Qed.
End lin3e567_amount.
