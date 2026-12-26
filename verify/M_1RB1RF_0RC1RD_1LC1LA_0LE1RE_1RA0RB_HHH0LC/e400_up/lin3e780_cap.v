From L3 Require lin3e107_cfold lin3e116_abs lin3e17_val lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e221_loop lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e38_lvk lin3e402_gate lin3e51_sweepv lin3e521_scale lin3e539_limit lin3e539_unwind lin3e540_touch lin3e621_fund lin3e628_space lin3e692_band lin3e692_train lin3e693_space lin3e694_gain lin3e694_tail lin3e779_back lin3e780_tip lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e216_room lin3e221_loop lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e521_scale lin3e539_limit lin3e539_unwind lin3e540_touch lin3e213_train lin3e214_end lin3e692_band lin3e692_train lin3e628_space lin3e693_space lin3e694_tail lin3e779_back lin3e780_tip lin3e38_lvk lin3e621_fund lin3e402_gate lin3e51_sweepv lin3e116_abs lin3e17_val lin3e107_cfold lin3e694_gain lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power p4.
Local Opaque p4 trv.
Lemma mass_from_tip C p x v ds ss r f :
 let h:=lin3e306_descend.left_gap C v in
 let e:=dbHeight C p in
 let J:=(lin3e371_end.endValue (PEof C) p (lin3e306_gap.deficit C x h)-Z.of_nat f)%Z in
 let M:=contact_mass C x h+trainMass p+(10+f) in
 5<=e -> driveBand e J ->
 cheapTip e (refill ds ss r (Z.to_nat (reward C p x v))) ->
 (Z.of_nat M<=32*p4 e)%Z.
Proof.
 intros h e J M L [G _] H. unfold cheapTip in H. rewrite tip_refill in H.
 assert (E:reward C p x v=(Z.of_nat M+J+p4 (S e)-4*Z.of_nat e-3)%Z).
 { unfold reward,endToken. fold h. unfold e,dbHeight,M,J. lia. }
 rewrite E in H. rewrite fourS in H.
 pose proof (lin3e38_lvk.p4_lin e L) as K. rewrite <-p4_eq in K. lia.
Qed.
Lemma train_ceiling e u J M :
 wide_scales4 e u -> driveBand e J -> (Z.of_nat M<=32*p4 e)%Z ->
 (trainPayment e u J M<=8192*p4 (S (u+e)))%Z.
Proof.
 intros Scale B G. pose proof (proj1 (proj2 (train_credit e u J Scale B))) as T.
 unfold wide_scales4 in Scale. unfold trainPayment,evenEnd.
 pose proof (proj1 (proj2 (risk_limit u e ltac:(lia) ltac:(lia)))).
 pose proof (four_pos u). pose proof (compare_p4 e (u+e) ltac:(lia)).
 rewrite fourS. lia.
Qed.
Lemma one_ceiling e p J M y :
 frozenScale e p -> driveBand e J -> (Z.of_nat M<=32*p4 e)%Z ->
 onePaid e p J M y -> (Z.of_nat y<=8192*p4 (S (S (p+e))))%Z.
Proof.
 intros [P Q] [B _] G [_ Y].
 change (olen1 (OA (dtsN p) 0)) with (trainMass p+15) in Y.
 destruct (risk_limit p e P ltac:(lia)) as (_ & U & V).
 pose proof (compare_p4 e (p+e) ltac:(lia)).
 assert (T:(trv p (afterDebit e p J)<=8*p4 (p+e))%Z).
 { rewrite p4plus. pose proof (four_pos e). pose proof (four_pos p).
   assert (L:(afterDebit e p J+2<=8*p4 e)%Z) by (unfold afterDebit,released;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
   pose proof (trv_formula p (afterDebit e p J)). nia. }
 unfold finalDrive in Y. rewrite !fourS. pose proof (four_pos e). lia.
Qed.
Theorem receipt_ceiling n Q p e t u f w y R :
 11<=u -> wide_scales4 e u -> cheapTip e w -> receipt n Q p e t u f w y R ->
 (Z.of_nat y<=8192*p4 (S (u+e)))%Z.
Proof.
 intros U Scale Tip (ds & ss & Bs & C & x & v & Ref & _ & _ & H & _ & Band & _ & Back).
 rewrite Ref in Tip. rewrite <-H in Tip,Band.
 pose proof (mass_from_tip C p x v ds ss (atDate (level n) Q) f
   ltac:(unfold wide_scales4 in Scale;lia) Band Tip) as Mass.
 rewrite H in Band,Mass. destruct t.
 - destruct u as [|a];[unfold wide_scales4 in Scale;lia|].
   replace (S a-1) with a in Back by lia.
   exact (one_ceiling e a _ _ _ ltac:(unfold frozenScale,wide_scales4 in *;lia) Band Mass (proj1 Back)).
 - rewrite (proj1 (proj1 Back)). exact (train_ceiling _ _ _ _ Scale Band Mass).
Qed.
