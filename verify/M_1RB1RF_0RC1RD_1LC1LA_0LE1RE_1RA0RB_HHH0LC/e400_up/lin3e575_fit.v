From L3 Require lin3e20_zone lin3e223_place lin3e35_hcr lin3e35_kap lin3e508_dist lin3e510_spans lin3e511_price lin3e514_deficit lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e20_zone lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Definition size4 ka := (2*S (Pnx (upstairs ka))+2)%nat.
Definition frozenFit ka t r w :=
 (14<=t<=ka /\ t<=r /\ r<=100*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 323285<=323285+87*w /\ 32*(323285+87*w)<=p4 r /\
 1600000<=1600000+30*w /\ 32*(1600000+30*w)<=p4 r.
Lemma amount4_fit ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 exists y:N, 15*Z.of_N y=(323285+87*w)+p4 ka*(1600000+30*w) /\
 4*Z.of_nat (size4 ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+r).
Proof.
 intros K (_ & _ & [b E] & _ & C & D & F & G). pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=128219+320000*Z.of_N (lK ka)+b*(87+30*p4 ka)).
 assert (A:15*x=(323285+87*w)+p4 ka*(1600000+30*w)).
 { unfold x. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (size4 ka)+7<=x) by (unfold size4,upstairs,Pnx;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). refine (conj A (conj B _)). clear - A C D F G H. nia.
Qed.
Lemma frozen_space ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 let h:=(ka+r-1)%nat in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=size4 ka /\ S h<=Pnx (upstairs ka))%nat /\
 8*Z.of_nat (size4 ka)+7<=p4 h.
Proof.
 intros K [(J & U & R) _]. pose proof (lK_Z ka ltac:(lia)) as D. rewrite <-p4_eq in D.
 pose proof (scale_bound ka ltac:(lia)) as X.
 intros h. split.
 - unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia.
 - assert (A:(ka+10<=h)%nat) by (unfold h;lia).
   pose proof (quad_le _ _ A) as B. rewrite quad_plus in B. change (p4 10) with 1048576 in B.
   pose proof (upper_level ka ltac:(lia)). pose proof (quad_pos ka).
   unfold size4,upstairs,Pnx. lia.
Qed.
