From L3 Require lin3d25_window lin3s6_kd.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Lemma cost_frozen P :
 (P mod 4=0)%nat ->
 let h:=Z.of_N (frozenCost P) in let A:=4^Z.of_nat P in
 0<=h<=512*(A*A) /\ h mod 4=0.
Proof.
 intros D h A. unfold h,frozenCost. rewrite bneedV_Z,LpF_eq by lia.
 pose proof (pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
 rewrite !Z.pow_add_r in E by lia.
 change (4^3) with 64 in E. pose proof (LpN_lin (2*P+2)). unfold A. replace (2*P+3-1)%nat with (2*P+2)%nat by lia. split;[split;lia|].
 apply Nat.mod_divide in D;[|lia]. destruct D as [w ->]. lia.
Qed.
Lemma saved_poly2 A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> b<=11*A -> 0<=a -> 4*a<=A ->
 2048*(A*A)<=Y -> 0<=h<=512*(A*A) -> 4*Y<=z<=32*Y ->
 let g:=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4) in
 0<=g /\ Y<=g-4-(128*A*b+E-(-(14*p+36)))-4-h<=64*Y.
Proof.
 intros H U V J B F D M L0 W S0 C Z0 g.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) D).
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold g. split;lia.
Qed.
Theorem saved_price2 P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) (B & H) (Z0 & V) g.
 pose proof (proj1 R) as L. pose proof (proj1 L) as W.
 destruct (cost_frozen P D) as [Cost Digit].
 pose proof (paid_space P ltac:(lia)) as U. rewrite p4_eq in U.
 destruct (saved_poly2 _ _ _ _ _ b a _ _ _ (A_big _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (L_A _ L) (og_full P R) (OGPE_R _ L) B H A X U Cost Z0) as [F E].
 pose proof (A_big _ L). assert (0<p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (T:Z.of_N g=z-4+4*a-KR P-tollL P-4-
   (128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psiE0f P)-4).
 { unfold g,save,hold,gz. rewrite <-(psiE0f_eq P R),<-(cOv4_eq P R).
   rewrite (Z2N.id z) by lia. unfold tollL.
   assert (K:0<=z-4+4*a-KR P-(lin3d25_window.UoN P+lin3s6_kd.KdC P)).
   { rewrite (KR_R P L),(UK_R P L). exact F. }
   rewrite (Z2N.id _ K). apply Z2N.id.
   rewrite (KR_R P L) at 1. rewrite (UK_R P L). unfold psiE0f. lia. }
 unfold tollL in T. rewrite (KR_R P L) in T at 1. rewrite (UK_R P L) in T. unfold psiE0f in T.
 split;[unfold priceB;lia|].
 assert (M:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
 apply Nat2Z.inj. unfold residueB,rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|lia]. destruct D as [w D].
 pose proof (f_equal Z.of_nat D) as N. rewrite Nat2Z.inj_mul in N.
 change (Z.of_nat 4) with 4 in N. lia.
Qed.
Lemma toll_eleven P : RegA P -> tollL P<=11*4^Z.of_nat P.
Proof.
 intro R. pose proof (proj1 R) as L. pose proof (n_A _ L). pose proof (L_A _ L). unfold tollL. rewrite (UK_R P L). lia.
Qed.
