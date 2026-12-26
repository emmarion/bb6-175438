From L3 Require lin3e20_zone lin3e223_place lin3e35_hcr lin3e35_kap lin3e508_dist lin3e511_price lin3e514_deficit lin3e534_size lin3e563_width lin3e83_law lin3e92_crossz lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e83_law lin3e92_crossz lin3e93_sweep.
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
From L3 Require Import lin3e514_deficit lin3e92_crossz lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From L3 Require Import lin3e563_width lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fitting_amount ka t r w : (60<=ka)%nat -> fitPrice ka t r w ->
 exists y:N, 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) /\
 4*Z.of_nat (extent ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+r).
Proof.
 intros K (_ & _ & [b E] & _ & C & D & F & G). pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=12819+32000*Z.of_N (lK ka)+b*(87+30*p4 ka)).
 assert (A:15*x=(32285+87*w)+p4 ka*(160000+30*w)).
 { unfold x. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (extent ka)+7<=x) by (unfold extent,upstairs,Pnx;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). refine (conj A (conj B _)). clear - A C D F G H. nia.
Qed.
Lemma fitting_space ka t r w : (60<=ka)%nat -> fitPrice ka t r w ->
 let h:=(ka+r-1)%nat in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=extent ka /\ S h<=upstairs ka)%nat /\
 8*Z.of_nat (extent ka)+7<=p4 h.
Proof.
 intros K [(J & U & R) _]. pose proof (pK_big ka ltac:(lia)).
 intros h. split.
 - unfold extent,h,pK,upstairs,upperP,Pnx,PK in *. lia.
 - assert (A:(ka+8<=h)%nat) by (unfold h;lia).
   pose proof (quad_le _ _ A) as B. rewrite quad_plus in B. change (p4 8) with 65536 in B.
   pose proof (upper_level ka ltac:(lia)). pose proof (quad_pos ka).
   unfold extent,upstairs,Pnx. lia.
Qed.
