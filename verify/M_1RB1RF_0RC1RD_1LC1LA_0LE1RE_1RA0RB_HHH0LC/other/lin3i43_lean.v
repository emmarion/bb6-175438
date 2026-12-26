From L3 Require lin3e111_marg lin3e123_tg lin3e20_zone lin3e27_geo lin3e318_three lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_fin lin3e41_tow lin3e42_fast lin3e714_train lin3e725_tag lin3e9_inv lin3f27_link lin3f56_lean lin3f57_clear lin3f62_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e111_marg lin3e123_tg lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker.
From L3 Require Import lin3e318_three lin3e41_fin lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3f27_link.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3f56_lean lin3f57_clear lin3e318_three lin3e39_inst lin3e41_fin lin3e42_fast lin3f62_scale.
Local Open Scope Z_scope.
Fixpoint czT (k i:nat) : Z := match i with O=>c2z k | S j=>17+18*Z.of_nat (PL k (S j))+10*czT k j end.
Fixpoint eT (k i:nat) : Z := match i with O=>0 | S j=>64*4^Z.of_nat (PL k (S j))+10*eT k j end.
Lemma cz_constf k i : czT k i=cTf k i+eT k i.
Proof.
 induction i as [|i IH];[cbn [czT cTf eT];ring|]. cbn [czT cTf eT]. rewrite IH,conl_closed. ring.
Qed.
Lemma cz_const k i : (3<=k)%nat -> czT k i=cT k i+eT k i.
Proof. intro K. rewrite <-(cTf_eq k i K). apply cz_constf. Qed.
Lemma pl_grow k i : (PL k 1+8*i<=PL k (S i))%nat.
Proof. induction i as [|i IH];[lia|]. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. Qed.
Lemma e_div k i t : (S t<=PL k 1)%nat -> (mZ t|eT k i).
Proof.
 intro L. induction i as [|i IH];[exists 0;reflexivity|]. cbn [eT].
 apply Z.divide_add_r;[|apply Z.divide_mul_r;exact IH]. apply Z.divide_mul_r.
 pose proof (pl_grow k i) as G.
 exists (4^Z.of_nat (PL k (S i)-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma cz_residue k i t : (3<=k)%nat -> (2*S t<=PbK k)%nat -> (kapT k i+(lamT i-1)*czT k i) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t i K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (cz_const k i K).
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 exact (residue_shift _ _ _ _ _ N0 R (e_div k i t L1)).
Qed.
Lemma lam_divides i : (4|lamT i).
Proof.
 induction i as [|i [q IH]];[exists 17079353344;reflexivity|].
 rewrite lamT_S. unfold lamNext. rewrite IH. exists (4*(q*muL (q*4))^2). ring.
Qed.
Lemma pl_up k i : Z.of_nat (PL k (S i))+3<=4^Z.of_nat i*(Z.of_nat (PL k 1)+3).
Proof.
 induction i as [|i IH];[change (4^Z.of_nat 0) with 1;lia|].
 change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma cz_abs k i B : Z.abs (c2z k)<=B -> 12*(Z.of_nat (PL k 1)+3)+17<=B ->
 Z.abs (czT k i)<=16^Z.of_nat i*B.
Proof.
 intros B0 B1. induction i as [|i IH];[change (16^Z.of_nat 0) with 1;cbn [czT];lia|].
 cbn [czT]. pose proof (pl_up k i) as U.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 assert (T0:1<=4^Z.of_nat i) by (apply Z.pow_le_mono_r with (b:=0) (a:=4) (c:=Z.of_nat i);lia).
 assert (T1:4^Z.of_nat i<=16^Z.of_nat i).
 { apply Z.pow_le_mono_l. lia. }
 set (T:=4^Z.of_nat i) in *. set (S6:=16^Z.of_nat i) in *. set (c:=czT k i) in *.
 set (Q:=Z.of_nat (PL k (S i))) in *. set (Q0:=Z.of_nat (PL k 1)) in *.
 assert (Qn:0<=Q0) by (unfold Q0;lia). assert (Qm:0<=Q) by (unfold Q;lia). clearbody T S6 c Q Q0.
 assert (A1:Q<=T*(Q0+3)) by lia.
 assert (A2:T*(Q0+3)<=S6*(Q0+3)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:S6*(12*(Q0+3)+17)<=S6*B) by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Theorem scale_ok_any k i : (7<=k)%nat -> scaleOK (PL k (S i)) (czT k i) (8*k+64+8*i).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 set (X:=4^Z.of_nat k) in *.
 assert (X7:4^7<=X) by (unfold X;apply Z.pow_le_mono_r;lia). change (4^7) with 16384 in X7.
 set (T:=4^Z.of_nat i).
 assert (T0:1<=T) by (unfold T;apply Z.pow_le_mono_r with (b:=0) (a:=4) (c:=Z.of_nat i);lia).
 pose proof (pl_up k i) as U. fold T in U.
 assert (Q0:Z.of_nat (PL k 1)=4*Z.of_nat (PK k)+8) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(T*(256*X))^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k (S i)+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   assert (Hz:z+1<=T*(256*X)).
   { unfold z. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. change (Z.of_nat 4) with 4. change (Z.of_nat 16) with 16.
     assert (A:T*(4*(Z.of_nat (PL k 1)+3)+5)<=T*(256*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
     clear - U A T0. lia. }
   transitivity ((z+1)^2);[clear - Y H;nia|apply Z.pow_le_mono_l;clear - H Hz;lia]. }
 assert (Bq:BQ y<=2048*((T*(256*X))^2)^4).
 { refine (Z.le_trans _ _ _ (BQ_poly y) _). apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 assert (D:4^Z.of_nat (8*k+64+8*i)=2^128*(X^8*T^8)).
 { unfold X,T. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8) (Z.of_nat k)),(Z.mul_comm (Z.of_nat 8) (Z.of_nat i)),!Z.pow_mul_r by lia.
   change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D.
 assert (E:((T*(256*X))^2)^4=2^64*(X^8*T^8)) by ring. rewrite E in Bq. clear E D M.
 set (B:=397*X+Z.of_N (lK k)+8+12*(Z.of_nat (PL k 1)+3)+17).
 pose proof (cz_abs k i B ltac:(unfold c2z,B;fold X;lia) ltac:(unfold B;lia)) as Ca.
 assert (E16:16^Z.of_nat i=T^2) by (unfold T;rewrite <-Z.pow_mul_r by lia;rewrite (Z.mul_comm (Z.of_nat i) 2),Z.pow_mul_r by lia;reflexivity). rewrite E16 in Ca.
 assert (X8:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 assert (T2:T<=T^2) by (rewrite <-(Z.pow_1_r T) at 1;apply Z.pow_le_mono_r;lia).
 assert (T8:T^2<=T^8) by (apply Z.pow_le_mono_r;lia).
 set (c:=czT k i) in *. set (Q:=Z.of_nat (PL k (S i))) in *. set (Qa:=Z.of_nat (PL k 1)) in *.
 set (t2:=T^2) in *. set (t8:=T^8) in *. set (x8:=X^8) in *. set (q:=BQ y) in *.
 assert (W1:9*Q+20<=t8*(9*(Qa+3)+20)).
 { assert (A:T*(Qa+3)<=t8*(Qa+3)) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 assert (W2:3*Z.abs c<=t8*(3*B)).
 { assert (A:t2*B<=t8*B) by (apply Z.mul_le_mono_nonneg_r;[unfold B;lia|exact T8]). lia. }
 assert (W3:Z.abs (9*Q+20+3*c)<=t8*(9*(Qa+3)+20+3*B)) by (clear - W1 W2;lia).
 assert (W4:192*2048*2^64*x8+(9*(Qa+3)+20+3*B)<=2^128*x8).
 { unfold B. change (2^64) with 18446744073709551616. change (2^128) with 340282366920938463463374607431768211456.
   clear - X7 X8 F G Q0. lia. }
 assert (W5:t8*(192*2048*2^64*x8+(9*(Qa+3)+20+3*B))<=t8*(2^128*x8)) by (apply Z.mul_le_mono_nonneg_l;[clear - T0 T2 T8;lia|exact W4]).
 clearbody t8 x8 q c Q Qa B. clear - Bq W3 W5.
 change (2^64) with 18446744073709551616 in *. change (2^128) with 340282366920938463463374607431768211456 in *. nia.
Qed.
Lemma room_any k i : (7<=k)%nat -> (i<=k)%nat ->
 (2*(8*k+64+8*i)<=PbK k /\ 8*k+64+8*i<=PL k (S i))%nat.
Proof.
 intros K I. destruct (exponent_room k K) as [_ _]. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 assert (S7:2^7<=2^Z.of_nat k) by (apply Z.pow_le_mono_r;lia).
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 pose proof (pl_grow k i) as Gr.
 split;[unfold PbK,P0K;lia|]. revert Gr. cbn [PL]. unfold Pnx,PK,P0K. lia.
Qed.
Theorem lean_any d r k i (u0:nat) :
 (7<=k)%nat -> (i<=k)%nat -> dP d=PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
 plainRow d r -> rapid d -> (2*(8*k+64+8*i)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K I EP EL EK A Rp U0. destruct (room_any k i K I) as [Cap AP].
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (czT k i) (8*k+64+8*i) (PbK k) u0 A ltac:(rewrite EL;exact (lam_divides i)) _ Cap
     ltac:(rewrite EP;exact AP) U0 ltac:(rewrite EP;exact (scale_ok_any k i K))).
   intros t T. rewrite EL,EK. exact (cz_residue k i t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
