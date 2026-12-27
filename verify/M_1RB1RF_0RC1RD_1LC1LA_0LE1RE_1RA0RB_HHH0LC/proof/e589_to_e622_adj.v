(* 24 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e110_to_h08_path e17_to_f74_low e232_to_e493_land e267_to_e581_range e269_to_e581_low e26_to_e485_digits
 e27_to_e28_merge e30_to_e40_chk e313_to_e593_input e343_to_e695_law e35_to_e36_word e38_to_e579_speed e38_to_e772_index e39_to_w08_pow
 e409_to_h50_bridge e424_to_e581_prices e491_to_e706_join e503_to_e538_tests e516_to_e715_compare e522_to_e567_amount e547_to_h17_limit
 e549_to_i12_two e565_to_exv_law e580_to_e581_gate e581_middle_to_words e585_to_e684_depth e92_to_e509_factor.
From L3 Require lin3e579_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e589_count.
Import lin3e565_seed lin3e565_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition requests h t := Nat.iter t thirdLength h.
Lemma lift_count z h :
 requests (Nat.iter z thirdDate h) z=h.
Proof.
 unfold requests. induction z as [|z IH];[reflexivity|].
 assert (E:forall a,thirdLength (thirdDate a)=a).
 { intro a. unfold thirdLength,thirdDate. symmetry. apply (Nat.div_unique _ _ _ 0);lia. }
 change (Nat.iter (S z) thirdLength (thirdDate (Nat.iter z thirdDate h))=h).
 replace (Nat.iter (S z) thirdLength (thirdDate (Nat.iter z thirdDate h))) with
   (Nat.iter z thirdLength (thirdLength (thirdDate (Nat.iter z thirdDate h)))).
 - rewrite E. exact IH.
 - generalize (thirdDate (Nat.iter z thirdDate h)). intro v. clear.
   induction z as [|z IH];[reflexivity|exact (f_equal thirdLength IH)].
Qed.
End lin3e589_count.

Module lin3e591_adjust.
Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e38_lvl lin3e267_law lin3e35_kap lin3e581_range lin3e568_cut
 lin3e550_first lin3e584_row lin3e584_plan lin3e588_cost lin3e9_unit lin3e591_transfer lin3e591_orbit lin3e591_price lin3e591_hit lin3e538_size
 lin3e493_match.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT cT PL mZ P0K.
Definition deltaAt z u j := markFactor z u j/15.
Definition corrected k z u j := target k (rowIndex z)+deltaAt z u j*impulse k.
Definition lastShift k z u := corrected k z u (u/2).
Definition correctedHit k z u := lastShift k z (S u)+4*lastShift k z (S (S u))+19.
Lemma adjustment_fifteen z : (15|adjustment z).
Proof.
 induction z as [|z IH].
 - change (15|gainDown (lamT 2)*scaled4 8 1).
   apply Z.divide_mul_r. exact (proj1 (factors4 8 1)).
 - change (15|gainDown (lamT (S (rowIndex z)))*adjustment z).
   apply Z.divide_mul_r. exact IH.
Qed.
Lemma delta_exact z u j :
 markFactor z u j=15*deltaAt z u j.
Proof.
 unfold deltaAt. assert (H:(15|markFactor z u j)).
 { unfold markFactor. apply Z.divide_mul_r,adjustment_fifteen. }
 destruct H as [a E]. rewrite E,Z.div_mul by lia. ring.
Qed.
Theorem plain_marker k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 let d:=profile k z in let v:=valueAt d (amount k z) u j in
 v mod mZ h=(AP (dP d)+3-corrected k z u j) mod mZ h.
Proof.
 intros K X Y J H Z0 V L d v.
 destruct (marker_formula k x y z u j h K X Y J H Z0 V L) as [q E].
 fold d v in E. rewrite delta_exact,<-Z.mul_assoc in E.
 apply (cancel15 _ _ _ q). unfold corrected. lia.
Qed.
Theorem plain_hit k x y z u h :
 let d:=profile k z in let r:=amount k z in
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 hitAt d r u mod mZ h=correctedHit k z u mod mZ h.
Proof.
 intros d r K X Y J H Z0 V F G.
 destruct (hit_formula k x y z u h K X Y J H Z0 V F G) as [q E].
 fold d r in E. unfold pairFactor in E. rewrite !delta_exact in E.
 symmetry. apply (cancel15 _ _ _ q).
 unfold correctedHit,lastShift,corrected,bill in *.
 rewrite Z.mul_sub_distr_l,E. ring.
Qed.
End lin3e591_adjust.

Module lin3e591_affine.
Import lin3e267_law lin3e584_row lin3e591_orbit lin3e591_price lin3e35_hcr lin3e591_hit lin3e591_adjust lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL lin3e9_inv.mZ lin3e35_kap.P0K.
Fixpoint constantPart i : Z :=
 match i with O=>6400 | S t=>10*constantPart t+600 end.
Definition basePart i := 32000*10^Z.of_nat i.
Definition lowTerm z f := constantPart (rowIndex z)+87*f.
Definition highTerm z f := basePart (rowIndex z)+30*f.
Theorem target_affine k i :
 (1<=k)%nat ->
 15*target k i=constantPart i+p4 k*basePart i.
Proof.
 intro K. induction i as [|i IH].
 - unfold basePart. rewrite p4_eq,(lK_Z k K). cbn [target constantPart]. change (10^Z.of_nat 0) with 1. ring.
 - unfold basePart in *. cbn [target constantPart].
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (15*(10*target k i+40)) with (10*(15*target k i)+600) by ring.
   rewrite IH. ring.
Qed.
Theorem corrected_affine k z u j :
 (1<=k)%nat ->
 let f:=markFactor z u j in
 15*corrected k z u j=lowTerm z f+p4 k*highTerm z f.
Proof.
 intro K. unfold corrected,lowTerm,highTerm,impulse. cbv zeta.
 rewrite Z.mul_add_distr_l,target_affine,delta_exact by exact K. ring.
Qed.
Theorem corrected_hit_affine k z u :
 (1<=k)%nat ->
 let f:=pairFactor z u in let i:=rowIndex z in
 15*correctedHit k z u=(5*constantPart i+285+87*f)+p4 k*(5*basePart i+30*f).
Proof.
 intro K. unfold correctedHit,lastShift,pairFactor. cbv zeta.
 assert (E:forall v:Z,15*(4*v)=4*(15*v)) by (intro;ring).
 rewrite !Z.mul_add_distr_l,E,!corrected_affine by exact K.
 unfold lowTerm,highTerm. ring.
Qed.
Lemma constant_unit i : exists w,constantPart i=1+3*w.
Proof.
 induction i as [|i [w E]];[exists 2133;reflexivity|].
 exists (203+10*w). cbn [constantPart]. rewrite E. ring.
Qed.
End lin3e591_affine.

Module lin3e591_land.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e15_ucls lin3e579_speed lin3e579_res lin3e579_sync lin3e267_landing
 lin3e35_kap lin3e40_x lin3e584_row lin3e584_plan lin3e585_unit lin3e585_origin lin3e585_age lin3e555_order lin3e586_gain lin3e9_unit lin3e38_sz
 lin3e40_reg lin3e38_lvk lin3e15_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT cT lin3e38_lvl.PL mZ P0K.
Lemma profile_class z : ClsD (rowClass z).
Proof.
 destruct z;apply clsX_D;[right;left|left];reflexivity.
Qed.
Lemma marker_mod4 k z u j :
 (60<=k)%nat -> (z<=k)%nat -> startDigits k z -> (j<=u)%nat ->
 valueAt (profile k z) (amount k z) u j mod 4=3.
Proof.
 intros K H V L. set (i:=rowIndex z). set (d:=profile k z). set (r:=amount k z).
 assert (B:(2*S 0<=PbK k)%nat) by (pose proof (bound5 k ltac:(lia));lia).
 rewrite <-(cT_mod4 k ltac:(lia) (S i)).
 apply (cancel_value d _ 0 _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k 0 (S i) ltac:(lia) B).
 - rewrite mass_mark by (exact (proj1 (profile_ok _ _ K H)) || exact L).
   unfold gainAt. rewrite <-Z.mul_assoc.
   assert (U:(1<=speed (S i)*(u-j)+digits i)%nat).
   { (apply Nat.le_trans with (m:=digits i);[unfold digits,speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia|apply Nat.le_add_l]). }
   pose proof (proj2 (scaled_width 0 _ (S i) _ (u-j) V) U) as A.
   change ((dlam d^Z.of_nat (u-j)*capital d r) mod mZ 0=0) in A.
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos 0);lia). reflexivity.
Qed.
Lemma land_range P cl r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=ceiling P ->
 RangeZG cl P r.
Proof.
 intros R [C U] [L B].
 pose proof (proj1 R) as H. pose proof (uOK_ub cl (proj1 C)).
 pose proof (A_big P R). pose proof (L_A P R). pose proof (p4_lin P ltac:(lia)).
 unfold ceiling in B. unfold RangeZG.
 rewrite (AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold RloG in *. lia.
Qed.
Lemma corrected_land P cl h X r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=ceiling P ->
 r mod 4=3 -> r mod mZ h=(AP P+3-X) mod mZ h ->
 WokG X cl P h 3=true -> LandG cl P (Z.to_N r).
Proof.
 intros R C B D E W. apply (WokG_land cl P h (r mod mZ h)).
 - destruct (residue_diff _ _ _ (mZ_pos h) E) as [q Q].
   unfold WokG in *. rewrite mod_mZ_4,D. change (3 mod 4) with 3 in W.
   replace (AP P+uD cl-(r mod mZ h-3)) with
     (X+uD cl-(3-3)+(r/mZ h-q)*mZ h).
   + rewrite Z_mod_plus_full. exact W.
   + pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)).
     rewrite Z.mul_sub_distr_r,(Z.mul_comm (r/mZ h)). clear - E H Q;lia.
 - rewrite Z2N.id by lia. reflexivity.
 - rewrite Z2N.id by lia. exact (land_range P cl r R C B).
Qed.
End lin3e591_land.

Module lin3e591_merge.
Import lin3e9_inv lin3e41_tow lin3e15_ucls lin3e503_direct lin3e579_res lin3e38_lvl lin3e267_law lin3e584_row lin3e522_pattern lin3e9_unit lin3e38_sz
 lin3e35_hcr lin3e28_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ lin3e35_kap.P0K.
Definition mergeCode X h := Z.to_N ((-(4*X+20)) mod 4^Z.of_nat (S (S h))).
Lemma corrected_debit k i h X r :
 let P:=PL k (S (S i)) in
 (3<=k)%nat -> (h<=PL k 2)%nat ->
 r mod mZ h=(AP P+3-X) mod mZ h ->
 Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h)))=mergeCode X h.
Proof.
 intros P K H E.
 destruct (residue_diff (r mod mZ h) _ _ (mZ_pos h)
   (eq_trans (Z.mod_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)) E)) as [w W].
 rewrite (AP_R P (regPL k _ K)) in W.
 pose proof (pow4_L P) as U.
 destruct (window_multiple k h i K H) as [q D]. fold P in D. rewrite D in U.
 assert (M:4^Z.of_nat (S (S h))=4*mZ h).
 { change (4^Z.of_nat (S (S h))=4*4^Z.of_nat (S h)).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 unfold mergeCode. rewrite M.
 replace (12*Z.of_nat P+16+4*(r mod mZ h)) with
    (-(4*X+20)+(2*q+w)*(4*mZ h)).
 - rewrite Z_mod_plus_full. reflexivity.
 - replace ((2*q+w)*(4*mZ h)) with (8*(q*mZ h)+4*(w*mZ h)) by ring. (clear - P U W; lia).
Qed.
Theorem corrected_merge k z h X r :
 let d:=profile k z in let P:=dP d in
 (60<=k)%nat -> (z<=k)%nat -> (h<PL k 2)%nat ->
 dlo d<=r<=dM d -> LandG (dcl d) P (Z.to_N r) ->
 r mod mZ h=(AP P+3-X) mod mZ h ->
 mwin false P h h (mergeCode X h)=true -> merge_test P (dD0 d) r.
Proof.
 intros d P K H U B L F T. destruct (profile_ok k z K H) as [D R]. fold d in D,R.
 destruct D as (_ & _ & Cl & A & _ & _ & E & _ & G & D0 & Hi & _ & _ & _ & Y).
 assert (J:(4<=P)%nat) by (unfold P;pose proof (proj1 (proj1 R));lia).
 rewrite <-(corrected_debit k (rowIndex z) h X r ltac:((clear - K; lia)) ltac:((clear - U; lia)) F) in T.
 exact (any_pattern P J _ _ eq_refl E G (dcl d) h h (r mod mZ h)
     r Cl ltac:((clear - A B F P d; lia)) L Y ltac:(unfold P;(clear - A B D0 F Hi P d; lia)) eq_refl T).
Qed.
End lin3e591_merge.

Module lin3e591_tests.
Import lin3e9_inv lin3e41_tow lin3e573_order lin3e15_ucls lin3e503_direct lin3e38_lvl lin3e35_kap lin3e568_cut lin3e550_first lin3e584_row
 lin3e584_plan lin3e585_marks lin3e585_guard lin3e587_inside lin3e588_cost lin3e591_adjust lin3e15_cross lin3e28_merge lin3e591_land lin3e591_merge
 lin3e580_sound.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ P0K.
Definition roomAt k h := 2*S h<=P0K k /\ h<PL k 2.
Definition markCert k z u j :=
 let P:=dP (profile k z) in let X:=corrected k z u j in
 exists h, roomAt k h /\ WokG X (rowClass z) P h 3=true /\
 (j=u/2 -> mwin false P h h (mergeCode X h)=true).
Definition childCert k z u :=
 let P:=dP (profile k z) in
 exists a h t, roomAt k h /\
 allGate (2*S P+2) a h t (Z.to_N (correctedHit k z u mod mZ h))=true.
Definition localCert k z n :=
 (forall u,u<n -> forall j,j<=u/2 -> ~readyDigits k (rowIndex z) (u-j) ->
   markCert k z u j) /\
 (forall l,5+4*l<=n -> ~feeReady k (rowIndex z) l -> childCert k z (1+4*l)).
Lemma one_mark k x y z u j :
 let d:=profile k z in let v:=valueAt d (amount k z) u j in
 60<=k -> firstPrice k x -> firstThird k x y -> z<=k -> ready k z ->
 j<=u/2 -> (dlo d<=v<=dM d)%Z -> markCert k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) v).
Proof.
 intros d v K X Y Z0 [_ [A L]] J B (h & [H W] & F & M).
 assert (U:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (plain_marker k x y z u j h K X Y H W Z0 L U) as E.
 pose proof (proj1 (proj2 (profile_ok k z K Z0))) as R.
 pose proof (corrected_land (dP d) (rowClass z) h (corrected k z u j) v
    R (profile_class z) B (marker_mod4 k z u j K Z0 A U) E F) as T.
 split;[exact T|intro Q].
 exact (corrected_merge k z h (corrected k z u j) v K Z0 W B T E (M Q)).
Qed.
Lemma cert_left k x y I z n :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k z -> billFor k I z n ->
 localCert k z n -> forall u,u<n -> leftTests k z u.
Proof.
 intros K X Y A [Z0 [_ Q]] [F _] u U.
 pose proof (proj1 (profile_ok k z K Z0)) as D.
 pose proof (proj1 (cost_exact k z n K Z0 (proj2 (proj2 A))) Q) as B.
 pose proof (fun j (J:j<=u/2) G=>one_mark k x y z u j K X Y Z0 A J
  (mark_in_range _ _ (n-1) u j D (proj1 (proj1 A)) B ltac:(lia) J) (F u U j J G)) as T.
 split;[intros j J G;exact (proj1 (T j J G))|intro G;exact (proj2 (T _ (le_n _) G) eq_refl)].
Qed.
End lin3e591_tests.

Module lin3e591_child.
Import lin3e9_inv lin3e41_tow lin3e570_row lin3e573_land lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e587_inside lin3e588_cost
 lin3e588_part lin3e591_adjust lin3e581_paid lin3e591_tests.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL mZ lin3e35_kap.P0K.
Lemma one_child k x y z u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> firstPrice k x -> firstThird k x y -> z<=k -> ready k z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) -> childCert k z u ->
 accepts (dP d) (hitAt d r u).
Proof.
 intros d r K X Y Z0 [C [_ L]] F (a & h & t & [H W] & G).
 pose proof (plain_hit k x y z u h K X Y H W Z0 L
    (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia))) as E.
 pose proof (proj1 (row_hit d r u (proj2 (profile_ok k z K Z0)) (proj1 C) F)) as B.
 exists a,h,t. rewrite <-E in G. fold d r in G.
 assert (Q:Z.to_N (hitAt d r u mod mZ h)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
Theorem cert_part k x y I z n :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k z -> billFor k I z n ->
 localCert k z n -> earlyPart k z n.
Proof.
 intros K X Y A B E.
 pose proof (cert_left k x y I z n K X Y A B E) as T.
 split;[exact T|intros l L U].
 apply (one_child k x y z _ K X Y (proj1 B) A);[|exact (proj2 E l L U)].
 intros u J.
 destruct A as [C [V R]]. destruct B as [Z0 [_ Q]].
 destruct (profile_ok k z K Z0) as [D S0].
 pose proof (proj1 (cost_exact k z n K Z0 R) Q) as W.
 apply (fund_inside _ _ (n-1) u D S0 (proj1 C) W ltac:(lia)).
 apply (proj2 (early_inside k z (n-1) u K Z0 V (proj1 C) W ltac:(lia))).
 exact (T u ltac:(lia)).
Qed.
End lin3e591_child.

Module lin3e591_path.
Import lin3e589_count lin3e591_tests.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL lin3e9_inv.mZ lin3e35_kap.P0K.
Definition certPath k h :=
 forall z,0<requests h z -> localCert k z (requests h z).
End lin3e591_path.

Module lin3e592_bounds.
Import lin3e508_dist lin3e584_row lin3e592_size lin3e592_limit lin3e591_affine lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Definition seedWidth i := (2*i+16)%nat.
Definition smallShift a d := -16<=a<=16 /\ -100<=d<=100 /\ ~ (3|a).
Definition seedValue i a d := a*constantPart i+15*d.
Lemma origin_bounds i :
 1<=constantPart i<=40000*p4 (2*i) /\ 1<=basePart i<=40000*p4 (2*i).
Proof.
 induction i as [|i [H G]];[vm_compute;repeat split;discriminate|].
 replace (2*S i)%nat with (S (S (2*i))) by lia. rewrite !quad_step.
 cbn [constantPart]. unfold basePart in *. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 pose proof (quad_pos (2*i)). split;lia.
Qed.
Lemma seed_bounds i a d : smallShift a d ->
 -1000000*p4 (2*i)<=seedValue i a d<=1000000*p4 (2*i).
Proof.
 intros [A [D _]]. unfold seedValue. pose proof (proj1 (origin_bounds i)).
 pose proof (quad_pos (2*i)). nia.
Qed.
Lemma seed_unit i a d f : smallShift a d ->
 ~ (15|seedValue i a d+87*f).
Proof.
 intros [_ [_ G]] [q E]. apply G. destruct (constant_unit i) as [v V].
 exists (5*q-5*d-29*f-a*v). unfold seedValue in E. rewrite V in E. nia.
Qed.
Lemma seed_small i a d : smallShift a d ->
 -p4 (seedWidth i)<=seedValue i a d /\ 2*seedValue i a d<=p4 (seedWidth i).
Proof.
 intro H. pose proof (seed_bounds i _ _ H). pose proof (quad_pos (2*i)).
 unfold seedWidth. rewrite quad_plus. change (p4 16) with 4294967296. lia.
Qed.
Lemma shifted_small z u a d f :
 let i:=rowIndex z in let c:=seedValue i a d+87*f in
 smallShift a d -> -16*p4 (envelope z u)<=f<=16*p4 (envelope z u) ->
 -p4 (extraWidth z u)<=c /\ 2*c<=p4 (extraWidth z u).
Proof.
 intros i c A F. pose proof (seed_bounds i a d A).
 pose proof (quad_le (2*i) (envelope z u+2*i) ltac:(lia)).
 pose proof (quad_le (envelope z u) (envelope z u+2*i) ltac:(lia)).
 pose proof (quad_pos (envelope z u)).
 unfold extraWidth,c. fold i. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.
End lin3e592_bounds.

Module lin3e592_room.
Import lin3e508_dist lin3e592_base lin3e591_tests lin3e40_w3 lin3e35_kap lin3e35_hcr lin3e592_limit lin3e510_spans lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma quad_square t : (12<=t)%nat -> 1920*(Z.of_nat t*Z.of_nat t)<=p4 t.
Proof.
 intro H. induction H as [|t H IH].
 - change (p4 12) with 16777216. lia.
 - rewrite quad_step,Nat2Z.inj_succ. nia.
Qed.
Lemma reserve_width z u :
 240*Z.of_nat (extraWidth z u)<=p4 (lock z u).
Proof.
 pose proof (base_room z u).
 pose proof (proj2 (extra_bounds z u)).
 pose proof (quad_square (lock z u) ltac:(lia)).
 rewrite <-Nat2Z.inj_mul in H1. lia.
Qed.
Lemma room_budget k h :
 (3<=k)%nat -> 120*Z.of_nat (S h)<=p4 k -> roomAt k h.
Proof.
 intros K B. rewrite p4_eq in B. unfold roomAt,P0K.
 pose proof (P3_u k K). pose proof (lK_Z k ltac:(lia)). split;lia.
Qed.
Theorem test_room k z u :
 (lock z u<=k)%nat ->
 roomAt k (testWidth k z u) /\
 (lock z u<=extraWidth z u)%nat /\
 240*Z.of_nat (extraWidth z u)<=p4 (lock z u).
Proof.
 intro H. pose proof (base_room z u). pose proof (reserve_width z u) as R.
 split;[|exact (conj (proj1 (extra_bounds z u)) R)].
 apply room_budget;[lia|].
 pose proof (quad_le _ _ H). pose proof (scale_bound k ltac:(lia)).
 unfold testWidth. lia.
Qed.
End lin3e592_room.

Module lin3e592_space.
Import lin3e508_dist lin3e584_row lin3e591_orbit lin3e591_price lin3e591_hit lin3e592_size lin3e592_base lin3e40_w3 lin3e35_kap lin3e35_hcr
 lin3e592_limit lin3e38_lvl lin3e592_room lin3e267_law lin3e591_adjust lin3e269_middle lin3e270_range lin3e581_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma width_margin k z u :
 let i:=rowIndex z in let P:=sizeAt k i in let h:=testWidth k z u in
 (lock z u<=k)%nat ->
 (5<=h /\ 2*h+h+2<=P)%nat /\
 16*Z.of_nat P+39<=p4 h /\ 24<=target k i /\
 256*(4*target k i+20)<p4 h.
Proof.
 intros i P h H. pose proof (base_room z u) as B.
 pose proof (in_range k i ltac:(lia)) as (_ & L & T & U).
 unfold powZ in L,U. rewrite <-p4_eq in L,U. fold P in L.
 assert (A:(span k i+4<=h)%nat) by (unfold span,h,testWidth,extraWidth,i;lia).
 pose proof (quad_le _ _ A) as Q. rewrite quad_plus in Q. change (p4 4) with 256 in Q.
 pose proof (proj1 (proj1 (test_room _ _ _ H))) as D. fold h in D.
 pose proof (sizes_grow k i) as M. change (PL k 2<=P)%nat in M.
 pose proof (P3_u k ltac:(lia)).
 pose proof (lK_Z k ltac:(lia)). unfold P0K in D. assert (5<=h)%nat by (unfold span in A;lia). repeat split;lia.
Qed.
Lemma correction_size k z u f :
 1<=f<=p4 (envelope z u) ->
 0<=f*impulse k /\ 65536*(f*impulse k)<=p4 (testWidth k z u).
Proof.
 intro F. pose proof (quad_pos k). unfold impulse.
 assert (A:f*(87+30*p4 k)<=117*p4 (k+envelope z u)).
 { rewrite quad_plus. nia. }
 assert (B:(k+envelope z u+12<=testWidth k z u)%nat) by (unfold testWidth,extraWidth;lia).
 pose proof (quad_le _ _ B) as Q. rewrite quad_plus in Q. change (p4 12) with 16777216 in Q.
 pose proof (quad_pos (k+envelope z u)). split;[nia|lia].
Qed.
Lemma marker_shape k z u j :
 15*(corrected k z u j-target k (rowIndex z))=markFactor z u j*impulse k.
Proof. unfold corrected. rewrite delta_exact. ring. Qed.
Lemma pair_shape k z u :
 15*(correctedHit k z u-bill k (rowIndex z))=pairFactor z u*impulse k.
Proof.
 unfold correctedHit,lastShift,bill,pairFactor.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc.
 rewrite <-!marker_shape. ring.
Qed.
Lemma hit_size k z u :
 let i:=rowIndex z in let h:=testWidth k z u in
 (lock z u<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=correctedHit k z u /\
 8*correctedHit k z u<p4 (S h).
Proof.
 intros i h H. pose proof (base_room z u).
 destruct (width_margin k z u H) as (_ & _ & T & B).
 pose proof (correction_size k z u _ (pair_size z u)) as [D U].
 pose proof (pair_shape k z u) as E. pose proof (bill_lower k i ltac:(lia)) as L.
 unfold bill in L,E. fold h i in B,E,U,T. rewrite quad_step. lia.
Qed.
End lin3e592_space.

Module lin3e592_last.
Import lin3e592_base lin3e592_limit lin3e493_match lin3e591_adjust lin3e581_range lin3e592_space lin3e580_digit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma shifted_last x y f t :
 (3<=t)%nat -> (p4 t|f) -> 15*(x-y)=f -> x mod 64=y mod 64.
Proof.
 intros T F H. destruct (Z.divide_trans _ _ _ (quad_div _ _ T) F) as [q Q].
 symmetry. exact (cancel15 2 x y q (eq_trans H Q)).
Qed.
Lemma child_suffix k z u :
 let x:=correctedHit k z u in x mod 64=43 \/ x mod 64=11.
Proof.
 intro x. pose proof (base_room z u) as B.
 rewrite (shifted_last x _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (pair_div z u)) (pair_shape k z u)).
 unfold bill. rewrite target_digit. destruct z;[left|right];reflexivity.
Qed.
End lin3e592_last.

Module lin3e592_word.
Import lin3e584_row lin3e592_size lin3e592_base lin3e592_limit lin3e592_room lin3e508_bound lin3s7_blk lin3e591_affine lin3e592_bounds lin3e592_credit
 lin3e267_law lin3e9_inv lin3e493_match lin3e579_res lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Definition adjusts z u f :=
 (p4 (lock z u)|f) /\ -16*p4 (envelope z u)<=f<=16*p4 (envelope z u).
Lemma low_copy y z u k a d f :
 let c:=seedValue (rowIndex z) a d in
 (lock z u<=k)%nat -> adjusts z u f ->
 residue15 y k (c+87*f) -> residue15 y (lock z u) c.
Proof.
 intros c H [[q Q] _] E.
 apply (shrink15 _ _ _ _ (87*q) H).
 replace (p4 (lock z u)*(87*q)) with (87*f) by (rewrite Q;ring). exact E.
Qed.
Lemma low_target y z u k a d :
 let i:=rowIndex z in let b:=seedWidth i in
 (lock z u<=k)%nat -> residue15 y (lock z u) (seedValue i a d) ->
 exists q,Z.of_N y=a*target k i+d+q*mZ b.
Proof.
 intros i b H C. pose proof (base_room z u) as U. fold i in U.
 assert (D:(S b<=lock z u)%nat) by (unfold b,seedWidth;lia).
 destruct (keep15 y _ _ _ D C) as [w W].
 destruct (quad_div (S b) k ltac:(lia)) as [v V].
 pose proof (target_affine k i ltac:(lia)) as R.
 rewrite V in R. unfold seedValue in W.
 rewrite p4_eq in W,R. fold (mZ b) in W,R.
 apply (residue_diff _ _ _ (mZ_pos b)).
 apply (cancel15 b _ _ (a*v*basePart i-w)). nia.
Qed.
Theorem credit_full y z u k a d f :
 let i:=rowIndex z in let b:=seedWidth i in
 (lock z u<=k)%nat -> smallShift a d -> adjusts z u f ->
 residue15 y k (seedValue i a d+87*f) ->
 (forall q,Z.of_N y=a*target k i+d+q*mZ b -> okW (lowW y b)) ->
 okW (lowW y (testWidth k z u)).
Proof.
 intros i b H A F R W.
 pose proof (low_copy y z u k a d f H F R) as L.
 destruct (low_target y z u k a d H L) as [q Q].
 destruct (test_room k z u H) as [_ [D B]].
 destruct (seed_small i a d A) as [X Y].
 destruct (shifted_small z u a d f A (proj2 F)) as [U V].
 pose proof (base_room z u) as T. fold i in T.
 pose proof (seed_unit i a d 0 A) as G. rewrite Z.mul_0_r,Z.add_0_r in G.
 exact (seeded_credit y b (lock z u) k (extraWidth z u) (seedValue i a d) (seedValue i a d+87*f) ltac:(unfold b,seedWidth;lia) H D B
    (W q Q) L G X Y (seed_unit i a d f A) U V R).
Qed.
End lin3e592_word.

Module lin3e592_seed.
Import lin3e584_row lin3e591_price lin3e591_hit lin3e592_size lin3e592_base lin3e592_limit lin3s7_blk lin3r20_jumpc lin3e591_affine lin3e592_bounds
 lin3e267_law lin3e9_inv lin3e592_word lin3e591_adjust lin3e581_low lin3e581_words lin3e269_low lin3e269_high lin3e269_suffix lin3e35_mwin
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma seed_marker k i y q : (8<=k)%nat -> (3<=i)%nat ->
 Z.of_N y=1*target k i+0+q*mZ (seedWidth i) ->
 okW (lowW y (seedWidth i)).
Proof.
 intros K I0 E.
 assert (C:forall j,(1<=j<=seedWidth i)%nat -> clearance (Z.of_N y) j).
 { intros j J. rewrite E. destruct (width_div j (seedWidth i) ltac:(lia)) as [b B].
   intros n H. rewrite B,Z.mul_assoc in H |- *.
   pose proof (all_clear k i 1 0 j ltac:(lia) I0 (or_introl (conj eq_refl eq_refl))
    ltac:(unfold seedWidth in J;lia) (n-q*b)).
   rewrite Z.mul_sub_distr_r in H0. lia. }
 destruct (safe_word y _ C) as (s & R & _).
 apply okb_ok. eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact R.
Qed.
Theorem marker_ok k z u j y :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 Z.of_N y=corrected k z u j -> okW (lowW y (testWidth k z u)).
Proof.
 intros I0 J H E. pose proof (base_room z u) as D.
 pose proof (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) as F.
 apply (credit_full y z u k 1 0 (markFactor z u j) H).
 - unfold smallShift. split;[lia|]. split;[lia|intros [v V];lia].
 - split;[exact (mark_div z u j J)|lia].
 - exists (highTerm z (markFactor z u j)). unfold seedValue. rewrite E,corrected_affine by lia.
   unfold lowTerm. ring.
 - intros q Q. exact (seed_marker k _ y q ltac:(lia) I0 Q).
Qed.
Lemma child_word k z u y a d b q :
 let h:=testWidth k z u in
 (lock z u<=k)%nat -> companion a d -> -2<=b<=1 -> a=5*b ->
 Z.of_N y=b*correctedHit k z u+(d-19*b)+q*mZ h ->
 okW (lowW y h).
Proof.
 intros h H C B A E. pose proof (base_room z u) as D.
 apply (credit_full y z u k a d (b*pairFactor z u) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
    (split;[lia|split;[lia|intros [v V];lia]]).
 - split;[apply Z.divide_mul_r,pair_div|pose proof (pair_size z u);nia].
 - assert (L:(k<=S h)%nat) by (unfold h,testWidth;lia).
   destruct (quad_div _ _ L) as [w W]. rewrite (p4_eq (S h)) in W. fold (mZ h) in W.
   exists (b*(5*basePart (rowIndex z)+30*pairFactor z u)+15*q*w).
   pose proof (corrected_hit_affine k z u ltac:(lia)) as G.
   rewrite E,W,A. unfold seedValue.
   replace (15*(b*correctedHit k z u+(d-19*b)+q*(w*p4 k))) with
    (b*(15*correctedHit k z u)+15*(d-19*b)+15*q*(w*p4 k)) by ring.
   rewrite G. ring.
 - intros r R. exact (shifted_clear a d k (rowIndex z) y (seedWidth (rowIndex z)) r ltac:(lia) ltac:(unfold rowIndex;lia)
    C ltac:(unfold seedWidth;lia) R).
Qed.
End lin3e592_seed.

Module lin3e592_gate.
Import lin3e584_row lin3e592_base lin3e591_tests lin3e592_limit lin3e592_room lin3s7_blk lin3e9_inv lin3e591_adjust lin3e592_seed lin3e270_range
 lin3e581_range lin3e592_space lin3e581_prices lin3e580_sound lin3e592_last lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma child_last k z u y h :
 Z.of_N y=correctedHit k z u -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct (child_suffix k z u) as [R|R];[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;exact R. }
 pose proof (N.div_mod y 64 ltac:(lia)) as V.
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Lemma child_words k z u y :
 let h:=testWidth k z u in let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 (lock z u<=k)%nat -> Z.of_N y=correctedHit k z u -> 8*y<M -> 2<=y ->
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros h M a H E U L.
 assert (D:Z.of_N M=mZ h) by apply powN.
 assert (B:a+2*y+2=M) by (unfold a;lia).
 fold h in D. split.
 - apply (child_word k z u _ 5 24 1 0 H (or_introl (conj eq_refl eq_refl)) ltac:(lia) eq_refl).
   fold h. lia.
 - split.
   + apply (child_word k z u _ (-10) (-40) (-2) 1 H
       (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
   + apply (child_word k z u _ (-10) (-44) (-2) 1 H
       (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
Qed.
Theorem early_child k z u :
 (lock z u<=k)%nat -> childCert k z u.
Proof.
 intro H. set (i:=rowIndex z). set (h:=testWidth k z u).
 exists h,h,0%nat. split;[exact (proj1 (test_room k z u H))|].
 set (y:=Z.to_N (correctedHit k z u)).
 destruct (hit_size k z u H) as [L U]. fold i h in L,U.
 assert (E:Z.of_N y=correctedHit k z u) by (unfold y;rewrite Z2N.id;lia).
 assert (B:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite p4_eq in U. fold (mZ h) in U.
 rewrite Z.mod_small by (clear - E L U h i y;lia). fold y.
 assert (T:8*y<4^N.of_nat (S h)) by lia.
 destruct (child_last k z u y h E T) as [A D].
 destruct (child_words k z u y H E T ltac:(lia)) as (F & G & J).
 destruct (width_margin k z u H) as ([W R] & V & _).
 fold h i in W,R,V.
 assert (Q:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 change (allGate (childN k i) h h 0 y=true).
 apply (both_prices (childN k i) h h y);try assumption;unfold childN in *;(clear - A D E L Q R T V W h i y;lia).
Qed.
End lin3e592_gate.

Module lin3e592_landing.
Import lin3e41_fin lin3e584_row lin3e592_base lin3e35_hcr lin3e592_limit lin3e38_lvl lin3s7_blk lin3e9_inv lin3e591_adjust lin3e269_low lin3e270_range
 lin3e592_space lin3e592_last lin3e538_unit lin3e9_unit lin3e20_zone lin3e38_sz lin3e15_cross lin3e39_ncfz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma aligned_AP k i : (3<=k)%nat -> (4|AP (sizeAt k i)).
Proof.
 intro K. set (P:=sizeAt k i).
 rewrite (AP_R P (regPL k _ K)).
 pose proof (pow4_L P) as L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 assert (A:Z.of_nat P=4*Z.of_nat (PL k (S i))+8).
 { unfold P,sizeAt. rewrite PL_S. unfold Pnx. lia. }
 exists (2*4^Z.of_nat P-3*Z.of_nat (PL k (S i))-9). lia.
Qed.
Lemma corrected_suffix k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat ->
 corrected k z u j mod 16=8.
Proof.
 intros I0 J. pose proof (base_room z u) as B.
 pose proof (shifted_last _ _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (mark_div z u j J)) (marker_shape k z u j)) as E.
 destruct (target_suffix k _ I0) as [q Q].
 rewrite Q in E. rewrite !Z.mod_eq in * by lia. lia.
Qed.
Lemma slide_landing k i h X :
 let P:=sizeAt k i in
 (3<=k)%nat -> (5<=h<=P)%nat -> 8*Z.of_nat P+11<=p4 h ->
 0<=X<p4 h -> X mod 16=8 -> okW (lowW (Z.to_N X) h) ->
 WokG X ucb3 P h 3=true.
Proof.
 intros P K J B U R O.
 set (c:=AP P+3-X).
 destruct (aligned_AP k i K) as [v E]. fold P in E.
 assert (M:c mod 4=3) by (unfold c;rewrite !Z.mod_eq in * by lia;lia).
 assert (V:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (D:Z.of_N (Z.to_N X)=X) by (rewrite Z2N.id;lia).
 assert (G:X<mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-p4_eq by lia. lia. }
 assert (A:Z.to_N ((AP P+0-(c-3)) mod mZ h)=Z.to_N X).
 { replace (AP P+0-(c-3)) with X by (unfold c;lia). rewrite Z.mod_small by lia. reflexivity. }
 assert (T:(Z.to_N X mod 16=8)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod,D;exact R).
 pose proof (next_landing P h c _ J ltac:(lia) M A ltac:(lia) T O) as F.
 unfold WokG in *. rewrite M in F. change (3 mod 4) with 3.
 replace (AP P+uD ucb3-(c-3)) with (X+uD ucb3-(3-3)) in F by (unfold c;lia). exact F.
Qed.
End lin3e592_landing.

Module lin3e592_marker.
Import lin3e584_row lin3e592_size lin3e592_base lin3e591_tests lin3e592_limit lin3e592_room lin3s7_blk lin3e591_adjust lin3e592_seed lin3e270_range
 lin3e592_space lin3e538_merge lin3e270_merge lin3e591_merge lin3e39_ncfz lin3e592_landing lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma slide_merge P h X :
 (5<=h /\ 2*h+h+2<=P)%nat -> 8*Z.of_nat P+11<=p4 h ->
 0<=X -> 4*X+20<p4 h -> X mod 16=8 -> okW (lowW (Z.to_N X) h) ->
 lin3e28_merge.mwin false P h h (mergeCode X h)=true.
Proof.
 intros [J K] B U L R O.
 assert (V:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (D:Z.of_N (Z.to_N X)=X) by (rewrite Z2N.id;(clear - U;lia)).
 assert (T:(Z.to_N X mod 16=8)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod,D;exact R).
 unfold mergeCode.
 replace (4*X+20) with (Z.of_N (4*Z.to_N X+20)) by lia.
 rewrite neg_dm by lia. exact (next_merge P h h (Z.to_N X) ltac:(clear - J;lia) K ltac:(clear - B T V;lia) ltac:(clear - L T V;lia) T O).
Qed.
Lemma marker_bound k z u j :
 (j<=u/2)%nat -> (lock z u<=k)%nat ->
 0<=corrected k z u j /\ 4*corrected k z u j+20<p4 (testWidth k z u).
Proof.
 intros J H. destruct (width_margin k z u H) as (_ & _ & T & U).
 pose proof (marker_shape k z u j).
 pose proof (correction_size k z u _
    (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia))) as [A B]. lia.
Qed.
Theorem early_marker k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 markCert k z u j.
Proof.
 intros I0 J H. set (i:=rowIndex z) in *.
 destruct (width_margin k z u H) as (A & B & _).
 pose proof (base_room z u).
 destruct (marker_bound k z u j J H) as [L U].
 pose proof (corrected_suffix k z u j I0 J) as R.
 pose proof (marker_ok k z u j (Z.to_N (corrected k z u j)) I0 J H
   (Z2N.id _ L)) as O.
 assert (E:rowClass z=ucb3) by (destruct z;[unfold i,rowIndex in I0;lia|reflexivity]).
 exists (testWidth k z u). split;[exact (proj1 (test_room k z u H))|].
 rewrite E. fold i in A,B.
 split.
 - exact (slide_landing k i (testWidth k z u) (corrected k z u j) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) R O).
 - intro. exact (slide_merge _ _ _ A ltac:(lia) L U R O).
Qed.
End lin3e592_marker.

Module lin3e592_path.
Import lin3e584_row lin3e585_marks lin3e591_tests lin3e592_limit lin3e592_gate lin3e592_marker lin3e591_path.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4.
Definition fourthTests k h :=
 forall u,u<h -> forall j,j<=u/2 -> ~readyDigits k 2 (u-j) -> markCert k 0 u j.
Theorem fourth_only k h : fourthTests k h <-> certPath k h.
Proof.
 split.
 - intros F z H. split.
   + intros u U j J G. destruct z as [|z].
     * exact (F u U j J G).
     * exact (early_marker k (S z) u j ltac:(unfold rowIndex;lia) J
          (mark_limit k _ _ _ J G)).
   + intros l _ G. exact (early_child k z _ (child_limit k z l G)).
 - intros F u U j J G.
   assert (H:0<lin3e589_count.requests h 0) by (change (0<h);lia).
   exact (proj1 (F 0 H) u U j J G).
Qed.
End lin3e592_path.

Module lin3e593_short.
Import Individual62 lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e508_dist lin3e508_bound lin3e267_law lin3e591_affine lin3e592_bounds lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition fourthForm a d :=
 (a=1 /\ d=16) \/ (a=4 /\ d=20) \/ (a=16 /\ d=80).
Lemma fourth_initial a d y : fourthForm a d ->
 residue15 y 21 (seedValue 2 a d) -> okW (lowW y 20).
Proof.
 intros F [q Q]. unfold seedValue in Q. change (constantPart 2) with 646600 in Q.
 change (p4 21) with 4398046511104 in Q.
 assert (R:(y mod 4398046511104=1466015546824 \/ y mod 4398046511104=1466015676148 \/
   y mod 4398046511104=1466016193488)%N).
 { pose proof (Z.mod_pos_bound (Z.of_N y) 4398046511104 ltac:(lia)).
   destruct F as [[-> ->]|[[-> ->]|[-> ->]]];[left|right;left|right;right];
   apply N2Z.inj;rewrite N2Z.inj_mod;
   change (Z.of_N 4398046511104) with 4398046511104;
   rewrite Z.mod_eq in * by lia;
   first [change (Z.of_N 1466015546824) with 1466015546824;lia|
          change (Z.of_N 1466015676148) with 1466015676148;lia|
          change (Z.of_N 1466016193488) with 1466016193488;lia]. }
 rewrite lowW_mod. change (4^N.of_nat 21)%N with 4398046511104%N.
 destruct R as [->|[->| ->]];apply okb_ok;vm_compute;reflexivity.
Qed.
Lemma fourth_seed k a d y q : (21<=k)%nat -> fourthForm a d ->
 Z.of_N y=a*target k 2+d+q*mZ 20 -> okW (lowW y 20).
Proof.
 intros K C E. apply (fourth_initial a d y C).
 pose proof (target_affine k 2 ltac:(lia)) as R.
 exists (a*p4 (k-21)*basePart 2+15*q).
 replace (p4 k) with (p4 21*p4 (k-21)) in R by (rewrite <-quad_plus;f_equal;lia).
 change (mZ 20) with (p4 21) in E.
 unfold seedValue. rewrite E.
 replace (15*(a*target k 2+d+q*p4 21)) with (a*(15*target k 2)+15*d+15*q*p4 21) by ring.
 rewrite R. ring.
Qed.
End lin3e593_short.

Module lin3e593_lift.
Import Individual62 lin3s7_blk lin3e508_bound lin3e591_affine lin3e592_bounds lin3e593_short lin3e592_base lin3e592_size lin3e592_limit lin3e592_word
 lin3e591_price lin3e591_adjust lin3e584_row.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma fourth_residue k u j y a d :
 (lock 0 u<=k)%nat -> Z.of_N y=a*corrected k 0 u j+d ->
 residue15 y k (seedValue 2 a d+87*(a*markFactor 0 u j)).
Proof.
 intros H E. pose proof (base_room 0 u).
 exists (a*highTerm 0 (markFactor 0 u j)).
 rewrite E. replace (15*(a*corrected k 0 u j+d)) with (a*(15*corrected k 0 u j)+15*d) by ring.
 rewrite corrected_affine by lia. unfold lowTerm,seedValue. change (rowIndex 0) with 2%nat. ring.
Qed.
Lemma fourth_factor a u j :
 (j<=u/2)%nat -> 1<=a<=16 -> adjusts 0 u (a*markFactor 0 u j).
Proof.
 intros J A. split;[apply Z.divide_mul_r,mark_div;exact J|].
 pose proof (factor_size 0 u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). nia.
Qed.
Lemma fourth_word k u j y a d :
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> fourthForm a d ->
 Z.of_N y=a*corrected k 0 u j+d ->
 okW (lowW y (testWidth k 0 u)).
Proof.
 intros H J C E. pose proof (base_room 0 u).
 apply (credit_full y 0 u k a d (a*markFactor 0 u j) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
   (split;[lia|split;[lia|intros [v V];lia]]).
 - apply fourth_factor;[exact J|unfold fourthForm in C;lia].
 - exact (fourth_residue k u j y a d H E).
 - intros q Q. exact (fourth_seed k a d y q ltac:(lia) C Q).
Qed.
Lemma fourth_last k u j y :
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> Z.of_N y=corrected k 0 u j+16 ->
 (y mod 256=200)%N.
Proof.
 intros H J E. pose proof (base_room 0 u).
 pose proof (fourth_residue k u j y 1 16 H ltac:(lia)) as R.
 pose proof (low_copy y 0 u k 1 16 _ H (fourth_factor 1 _ _ J ltac:(lia)) R) as A.
 destruct (keep15 y 4 (lock 0 u) _ ltac:(lia) A) as [q Q].
 change (15*Z.of_N y=646840+256*q) in Q.
 apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N y mod 256=200).
 pose proof (Z.mod_pos_bound (Z.of_N y) 256 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
Qed.
End lin3e593_lift.

Module lin3e593_mark.
Import Individual62 lin3e9_unit lin3e9_inv lin3e15_cross lin3e40_x lin3e593_input lin3e592_base lin3e592_limit lin3e592_space lin3e592_marker
 lin3e592_landing lin3e591_adjust lin3e584_row lin3e593_lift lin3e270_range lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma fourth_wok k u j :
 let P:=sizeAt k 2 in let h:=testWidth k 0 u in let X:=corrected k 0 u j in
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> WokG X ucf3A P h 3=true.
Proof.
 intros P h X H J. pose proof (base_room 0 u).
 destruct (width_margin k 0 u H) as ([B C] & V & _).
 change (rowIndex 0) with 2%nat in C,V. fold P h in B,C,V.
 destruct (marker_bound k 0 u j J H) as [L U]. fold X h in L,U.
 set (c:=AP P+3-X). set (y:=Z.to_N (X+16)).
 assert (D:Z.of_N y=X+16) by (unfold y;rewrite Z2N.id;lia).
 pose proof (fourth_last k u j y H J D) as T.
 pose proof (fourth_word k u j y 1 16 H J (or_introl (conj eq_refl eq_refl)) ltac:(fold X;(clear - D L T X y;lia))) as O.
 destruct (aligned_AP k 2 ltac:(lia)) as [v E]. fold P in E.
 assert (M:c mod 4=3).
 { apply (f_equal Z.of_N) in T. rewrite N2Z.inj_mod,D in T.
   change ((X+16) mod 256=200) in T. unfold c. rewrite !Z.mod_eq in * by lia. lia. }
 assert (W:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (G:X+16<mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-p4_eq by lia. clear - B C L P T U V X h y;lia. }
 assert (A:Z.to_N ((AP P+16-(c-3)) mod mZ h)=y).
 { replace (AP P+16-(c-3)) with (X+16) by (unfold c;(clear - P X;lia)). rewrite Z.mod_small by lia. reflexivity. }
 pose proof (fourth_input P h c y ltac:(clear - A B C L P T X c h y;lia) ltac:(clear - L P T V W X c h y;lia) M A ltac:(clear - A B C G L P T U V W X c h y;lia) T O) as F.
 unfold WokG in *. rewrite M in F. change (3 mod 4) with 3.
 replace (AP P+uD ucf3A-(c-3)) with (X+uD ucf3A-(3-3)) in F by (unfold c;(clear - P X;lia)). exact F.
Qed.
End lin3e593_mark.

Module lin3e593_merge.
Import Individual62 lin3s7_blk lin3e28_merge lin3e593_input lin3e592_base lin3e592_limit lin3e592_space lin3e592_marker lin3e591_adjust lin3e591_merge
 lin3e584_row lin3e593_lift lin3e270_range lin3e270_merge lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma fourth_merge k u j :
 let P:=sizeAt k 2 in let h:=testWidth k 0 u in let X:=corrected k 0 u j in
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> mwin false P h h (mergeCode X h)=true.
Proof.
 intros P h X H J.
 destruct (width_margin k 0 u H) as ([B C] & V & _).
 change (rowIndex 0) with 2%nat in C,V. fold P h in B,C,V.
 destruct (marker_bound k 0 u j J H) as [L U]. fold X h in L,U.
 set (y:=Z.to_N (4*X+20)).
 assert (D:Z.of_N y=4*X+20) by (unfold y;rewrite Z2N.id;lia).
 pose proof (fourth_word k u j y 4 20 H J
    (or_intror (or_introl (conj eq_refl eq_refl))) D) as F.
 pose proof (fourth_word k u j (4*y)%N 16 80 H J
    (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(fold X;lia)) as G.
 assert (W:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 unfold mergeCode. rewrite <-D,neg_dm by lia.
 apply (merge_word y P h ltac:(lia) C ltac:(lia) ltac:(lia) ltac:(lia)).
 - apply N2Z.inj. rewrite N2Z.inj_mod,D. change ((4*X+20) mod 4=0).
   rewrite Z.mod_eq by lia. lia.
 - apply leading_ok;[rewrite lin3s7_blk.pow4_S;lia|exact F].
 - apply leading_ok;[rewrite lin3s7_blk.pow4_S;lia|exact G].
Qed.
End lin3e593_merge.

Module lin3e593_free.
Import Individual62 lin3e592_limit lin3e591_path lin3e592_path lin3e592_room lin3e593_mark lin3e593_merge.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem fourth_free k h : fourthTests k h.
Proof.
 intros u _ j J G. pose proof (mark_limit k 0 u j J G) as H.
 exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u H))|].
 split;[exact (fourth_wok k u j H J)|intro;exact (fourth_merge k u j H J)].
Qed.
Theorem independent_tests k h : certPath k h.
Proof. exact (proj1 (fourth_only k h) (fourth_free k h)). Qed.
End lin3e593_free.

Module lin3e622_adj.
Import lin3e508_dist lin3e584_row lin3e591_orbit lin3e591_price lin3e592_size lin3e592_base lin3e592_limit lin3e591_affine lin3e591_adjust
 lin3e581_range lin3e592_space lin3e580_digit lin3e592_last lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Definition adjacent z u :=
 markFactor z u (u/2)+4*markFactor z (S u) (S u/2).
Definition adjacentHit k z u :=
 lastShift k z u+4*lastShift k z (S u)+19.
Theorem adjacent_div z u : (p4 (lock z u)|adjacent z u).
Proof.
 unfold adjacent. apply Z.divide_add_r;[|apply Z.divide_mul_r].
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u u ltac:(lia))) (mark_div z _ _ (le_n _))).
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S u) ltac:(lia))) (mark_div z _ _ (le_n _))).
Qed.
Lemma adjacent_size z u : 1<=adjacent z u<=p4 (envelope z u).
Proof.
 pose proof (mark_size z u (u/2) ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)).
 pose proof (mark_size z (S u) (S u/2) ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)).
 pose proof (quad_le _ _ (width_le z u (S (S u)) ltac:(lia))).
 pose proof (quad_le _ _ (width_le z (S u) (S (S u)) ltac:(lia))).
 unfold adjacent,envelope. rewrite quad_plus. change (p4 2) with 16. lia.
Qed.
Lemma adjacent_shape k z u :
 15*(adjacentHit k z u-bill k (rowIndex z))=adjacent z u*impulse k.
Proof.
 unfold adjacentHit,lastShift,bill,adjacent.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc.
 rewrite <-!marker_shape. ring.
Qed.
Lemma adjacent_size_hit k z u :
 let i:=rowIndex z in let h:=testWidth k z u in
 (lock z u<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=adjacentHit k z u /\
 8*adjacentHit k z u<p4 (S h).
Proof.
 intros i h H. pose proof (base_room z u).
 destruct (width_margin k z u H) as (_ & _ & T & B).
 pose proof (correction_size k z u _ (adjacent_size z u)) as [D U].
 pose proof (adjacent_shape k z u) as E. pose proof (bill_lower k i ltac:(lia)) as L.
 unfold bill in L,E. fold h i in B,E,U,T. rewrite quad_step. lia.
Qed.
Theorem adjacent_affine k z u :
 (1<=k)%nat ->
 let f:=adjacent z u in let i:=rowIndex z in
 15*adjacentHit k z u=(5*constantPart i+285+87*f)+p4 k*(5*basePart i+30*f).
Proof.
 intro K. unfold adjacentHit,lastShift,adjacent. cbv zeta.
 assert (E:forall v:Z,15*(4*v)=4*(15*v)) by (intro;ring).
 rewrite !Z.mul_add_distr_l,E,!corrected_affine by exact K.
 unfold lowTerm,highTerm. ring.
Qed.
Lemma adjacent_suffix k z u :
 let x:=adjacentHit k z u in x mod 64=43 \/ x mod 64=11.
Proof.
 intro x. pose proof (base_room z u) as B.
 rewrite (shifted_last x _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (adjacent_div z u)) (adjacent_shape k z u)).
 unfold bill. rewrite target_digit. destruct z;[left|right];reflexivity.
Qed.
End lin3e622_adj.
