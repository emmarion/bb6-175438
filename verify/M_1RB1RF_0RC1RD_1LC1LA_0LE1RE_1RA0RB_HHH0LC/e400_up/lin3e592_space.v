From L3 Require lin3e267_law lin3e269_middle lin3e270_range lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e40_w3 lin3e508_dist lin3e581_range lin3e584_row lin3e591_adjust lin3e591_hit lin3e591_orbit lin3e591_price lin3e592_base lin3e592_limit lin3e592_room lin3e592_size lin3e93_sweep.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e584_row lin3e591_orbit lin3e591_price lin3e591_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_base lin3e40_w3 lin3e35_kap lin3e35_hcr lin3e592_limit lin3e38_lvl lin3e592_room lin3e267_law lin3e591_adjust lin3e269_middle lin3e270_range lin3e581_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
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
