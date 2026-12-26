From L3 Require lin3e20_zone lin3e223_place lin3e35_hcr lin3e35_kap lin3e481_width lin3e493_match lin3e504_age lin3e504_hist lin3e508_dist lin3e510_size lin3e511_rem lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e83_law lin3e92_crossz lin3e504_age lin3e504_hist lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match lin3e511_rem lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma upper_level ka : (3<=ka)%nat -> 3*Z.of_nat (upperP ka)=184*p4 ka-40.
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)). rewrite <-p4_eq in H.
 unfold upperP,Pnx,PK,P0K. lia.
Qed.
Lemma upper_room ka d : (spanT d<=ka)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in let P:=upperP ka in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat /\
 (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N.
Proof.
 intros D h P. assert (K:(20<=ka)%nat) by (unfold spanT in *;lia).
 split.
 - pose proof (pK_big ka ltac:(lia)). unfold P,upperP,Pnx,PK,pK,h,widthR in *. lia.
 - pose proof (upper_level ka ltac:(lia)) as E. fold P in E.
   pose proof (quad_le (ka+5) h ltac:(unfold h,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 5) with 1024 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. lia.
Qed.
Theorem upper_residue_price ka d j h x :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=baseA d j+p4 ka*baseB d j ->
 aged ka j (due ka d) mod mZ h=
 (-3*Z.of_nat (upperP ka)-5-Z.of_N x) mod mZ h.
Proof.
 intros K W A. destruct (paid_low ka d j (S h) K W) as [z E].
 pose proof (upper_level ka ltac:(lia)) as L.
 rewrite (p4_eq (S h)) in E. fold (mZ h) in E.
 unfold fixedFee,comp in E. unfold baseA,baseB in A.
 apply (cancel15 _ _ _ (-z)).
 ring_simplify in E. ring_simplify in A. ring_simplify. nia.
Qed.
