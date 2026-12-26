From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e20_zone lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_wakef lin3e98_real lin3e111_marg lin3e123_tg lin3e707_train lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Lemma cell_shift p :
 1<=p -> kapG 1 (S p)=N.of_nat (S p) -> kapG 2 p=N.of_nat p.
Proof.
 intros L H. pose proof (LpN_lin p).
 change (kapG 1 (1+p)=N.of_nat (S p)) in H.
 rewrite kapG_split in H by lia.
 change (1+kapG 2 p=N.of_nat (S p))%N in H. lia.
Qed.
Theorem child_length P : ChSz P -> fzOK (2*P+3).
Proof.
 intro H. set (p:=2*P+3).
 assert (A:1<=p) by (unfold p;lia).
 assert (E:kapG 1 (S p)=N.of_nat (S p)).
 { replace (S p) with (2*P+4) by (unfold p;lia). exact (proj1 (proj2 (proj2 H))). }
 pose proof (cell_shift p A E) as B. pose proof (LpN_lin p) as D. rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. unfold fzOK. rewrite fzcl_eq. lia.
Qed.
Lemma size_check P g :
 ChSz P -> (bneedV (2*P+3)<=g)%N -> bchkV (2*P+3) g=true.
Proof.
 intros H U. unfold bchkV. rewrite (child_length _ H).
 rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 3 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) U). reflexivity.
Qed.
Lemma room_frozen P :
 128<=P -> (p4 (2*P+1)<=frzroom KV (2*P+3)<=64*p4 (Pnx P))%Z.
Proof.
 intro H. unfold frzroom. cbn [isV]. replace (2*P+3-1) with (2*P+2) by lia.
 split.
 - rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+2)).
   assert (p4 (2*P+1)<=4^Z.of_nat (S (2*P+2)))%Z by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
   pose proof (big_price (2*P+1) ltac:(lia)). lia.
 - pose proof (proj2 (six_bound (2*P+2) (Pnx P) ltac:(unfold Pnx;lia))) as B.
   rewrite LpF_eq in B. exact B.
Qed.
