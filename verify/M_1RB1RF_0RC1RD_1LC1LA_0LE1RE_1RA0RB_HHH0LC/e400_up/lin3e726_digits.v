From L3 Require lin3e20_zone lin3e223_place lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e437_six lin3e548_count lin3e554_source lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align lin3e717_digits lin3e725_tag lin3e83_law lin3e9_inv.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e39_inst lin3e41_tow lin3e83_law lin3e223_place lin3e548_count lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e717_digits lin3e41_fin lin3e437_six lin3e554_source lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque kap3K lam3 horizonX initialUpper.
Lemma scales_late a : (256+16*a<=bound_age (S (S (S a))))%nat.
Proof.
 induction a as [|a IH];[cbn;lia|].
 change (256+16*S a<=4*bound_age (S (S (S a)))+12)%nat. lia.
Qed.
Lemma second_room k u j :
 (7<=k)%nat -> (horizonX k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=Pnx (upperP k))%nat.
Proof.
 intros K A J.
 pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k K)).
 pose proof (scales_late (k-7)). pose proof (psize k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,upperP,Pnx,PbK,pK in *. unfold PK. lia.
Qed.
Lemma clock_digits d r c cap j a u :
 LvD d -> (4|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (j+a<=u)%nat -> (2*a<=cap)%nat ->
 exists w,valueAt d r u j-c=w*4^Z.of_nat a.
Proof.
 intros L [b B] Res. revert u. induction a as [|a IH];intros u A T.
 - exists (valueAt d r u j-c). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|]. destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (Res a T) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact L||lia).
   exists (b*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   rewrite Z.mul_add_distr_r.
   replace (b*w*(4*4^Z.of_nat a)) with (dlam d*(w*4^Z.of_nat a)) by (rewrite B;ring).
   rewrite <-W,<-V. ring.
Qed.
Lemma show_dkap k : dkap (secondD k)=kap3K k.
Proof. exact (eq_sym (kap3K_T k)). Qed.
Lemma show_dlam k : dlam (secondD k)=lam3.
Proof. exact (eq_sym lam3_T). Qed.
Theorem second_digits k u j :
 (7<=k)%nat -> (horizonX k<=u)%nat -> (j<=(u+1)/2)%nat ->
 exists w,valueAt (secondD k) (initialUpper k) u j-c3z k=w*4^Z.of_nat (clearanceExp k).
Proof.
 intros K U J. destruct (second_room k u j K U J) as (A & B & _).
 refine (clock_digits _ _ _ _ _ _ _ (proj1 (proj1 (plain_second k K))) _ _ A B).
 - change (4|lam3). destruct lam3_div16 as [a E]. exists (a*4^15). rewrite E. ring.
 - intros t H. rewrite (show_dkap k), (show_dlam k). exact (hres3_K k t ltac:(lia) H).
Qed.
