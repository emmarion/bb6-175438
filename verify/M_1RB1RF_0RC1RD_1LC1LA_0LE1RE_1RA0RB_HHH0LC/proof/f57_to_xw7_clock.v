(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e107_to_e472_return e111_conv_to_int e221_to_e308_gate e270_to_e615_leaf e318_to_i23_rows e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e556_to_i44_tape.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3f57_clear.
Import lin3e9_inv lin3e38_sz lin3e39_inst lin3e41_tow lin3e111_marg lin3e227_upper lin3e714_train lin3b1_jump lin3e659_bound lin3e664_prefix lin3e725_tag
 lin3f56_lean.
Local Opaque lin3e573_order.valueAt wideMarker.
Definition scaleOK (P:nat) c (a:nat) :=
 forall y:nat,(y<=lin3e714_train.limit P)%nat -> 192*BQ y+Z.abs (9*Z.of_nat P+20+3*c)<=4^Z.of_nat a.
Lemma pow_div_le (m n:nat) : (m<=n)%nat -> (4^Z.of_nat m | 4^Z.of_nat n).
Proof. intro H. destruct (pow4_div m n H) as [t E]. exists t. exact E. Qed.
(* s unmarked dates fix min a (v s) digits *)
Lemma clock_fast d r c cap v j a s : forall u,
 LvD d -> (4^Z.of_nat v | dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (j+s<=u)%nat -> (2*a<=cap)%nat ->
 (4^Z.of_nat (Nat.min a (v*s)) | lin3e573_order.valueAt d r u j-c).
Proof.
 induction s as [|s IH];intros u L [b B] Res T Cap.
 - rewrite Nat.mul_0_r,Nat.min_0_r. cbn [Z.of_nat]. rewrite Z.pow_0_r. apply Z.divide_1_l.
 - destruct u as [|u];[lia|]. specialize (IH u L (ex_intro _ b B) Res ltac:(lia) Cap).
   rewrite (lin3e665_align.aged_mark d r u j L ltac:(lia)).
   replace (dlam d*lin3e573_order.valueAt d r u j+dkap d-c) with (dlam d*(lin3e573_order.valueAt d r u j-c)+(dkap d+(dlam d-1)*c)) by ring.
   apply Z.divide_add_r.
   + rewrite B. destruct IH as [w W]. rewrite W.
     assert (Hm:(Nat.min a (v*S s)<=v+Nat.min a (v*s))%nat) by lia.
     destruct (pow4_div _ _ Hm) as [t E]. exists (b*w*t).
     rewrite Nat2Z.inj_add,Z.pow_add_r in E by lia. replace (b*4^Z.of_nat v*(w*4^Z.of_nat (Nat.min a (v*s)))) with (b*w*(4^Z.of_nat v*4^Z.of_nat (Nat.min a (v*s)))) by ring.
     rewrite E. ring.
   + destruct a as [|a];[cbn [Nat.min Z.of_nat];rewrite Z.pow_0_r;apply Z.divide_1_l|].
     pose proof (Res a ltac:(lia)) as E. apply Z.mod_divide in E;[|pose proof (mZ_pos a);(clear - H0 IH;lia)]. unfold mZ in E.
     refine (Z.divide_trans _ _ _ (pow_div_le _ _ _) E). lia.
Qed.
Theorem clear_fast d r c (a cap u0 v s:nat) :
 let P:=dP d in
 lin3e725_tag.plainRow d r -> (4^Z.of_nat v|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (2*a<=cap)%nat -> (a<=P)%nat -> (a<=v*s)%nat -> (2*s<=u0)%nat -> scaleOK P c a ->
 clearOK d r u0.
Proof.
 intros P A Dv Res Cap AP As U0 Sc u y P' x U Y. change P' with P in *.
 pose proof (proj1 A) as V. pose proof (proj1 (lin3e664_prefix.usable d r u V)) as B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (clock_fast d r c cap v (lin3e659_bound.wideMarker d r u) a s u (proj1 V) Dv Res ltac:(lia) Cap) as W0.
 rewrite (Nat.min_l _ _ As) in W0. destruct W0 as [w W]. fold x in W.
 assert (W':x-c=w*4^Z.of_nat a) by (clear - Dv W x;lia). clear W. rename W' into W.
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (pow4_div a P AP) as [b Bq].
 pose proof (L_A P L) as G. specialize (Sc y Y).
 unfold tollL. rewrite (UK_R P L).
 set (M:=4^Z.of_nat a) in *.
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*c)) by lia.
 set (z:=32*b-3*w) in *.
 assert (M0:0<=M) by (unfold M;apply Z.pow_nonneg;lia).
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(clear - Dv M M0;lia) ltac:(clear - Dv l z;lia)). lia.
 - assert (z<>0) by (intro N;rewrite N in E;lia).
   pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(clear - Dv M M0;lia) ltac:(clear - Dv H0 g z;lia)). lia.
Qed.
End lin3f57_clear.

Module lin3f62_scale.
Import lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e111_marg lin3e123_tg lin3e714_train lin3e39_inst lin3e42_fast.
Lemma conl_closed n : CONLf n=18*Z.of_nat n+13-64*4^Z.of_nat n.
Proof.
 unfold CONLf.
 replace (Z.of_nat (S (2*n+4))) with (Z.succ (Z.of_nat (S (2*n+3)))) by lia.
 rewrite Z.pow_succ_r by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 set (a:=4^Z.of_nat n). set (b:=4^Z.of_nat (S (2*n+3))).
 replace (54*Z.of_nat n+39-48*(4*a)-8*b+2*(4*b)) with ((18*Z.of_nat n+13-64*a)*3) by ring.
 apply Z.div_mul. lia.
Qed.
Lemma residue_shift m kp l c e : m<>0 -> (kp+(l-1)*c) mod m=0 -> (m|e) -> (kp+(l-1)*(c+e)) mod m=0.
Proof.
 intros N R D. apply (Z.mod_divide _ _ N). apply (Z.mod_divide _ _ N) in R.
 replace (kp+(l-1)*(c+e)) with ((kp+(l-1)*c)+(l-1)*e) by ring.
 apply Z.divide_add_r;[exact R|apply Z.divide_mul_r;exact D].
Qed.
Lemma third_poly k y :
 (4<=k)%nat -> (y<=lin3e714_train.limit (PL k 3))%nat ->
 BQ y<=2^107*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (V:Z.of_nat (4*PL k 3+16)+1<=4096*X) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(4096*X)^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k 3+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((4096*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Lemma line_pow k : (5<=k)%nat -> 128*Z.of_nat k<4^Z.of_nat k.
Proof. intro K. induction K as [|k K IH];[vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Lemma exponent_room k : (5<=k)%nat ->
 (2*(8*k+64)<=PbK k /\ 8*k+64<=PL k 3)%nat.
Proof.
 intro K. pose proof (lK_Z k ltac:(lia)) as G.
 assert (H:128*Z.of_nat k<4^Z.of_nat k) by exact (line_pow k K).
 cbn [PL]. unfold Pnx,PK,PbK,P0K. lia.
Qed.
End lin3f62_scale.

Module lin3i43_lean.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e111_marg lin3e123_tg lin3e714_train lin3f57_clear lin3e39_inst lin3e42_fast
 lin3f62_scale.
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
 assert (Qn:0<=Q0) by (unfold Q0;lia). assert (Qm:0<=Q) by (unfold Q;(clear;lia)). clearbody T S6 c Q Q0.
 assert (A2:T*(Q0+3)<=S6*(Q0+3)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:S6*(12*(Q0+3)+17)<=S6*B) by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Theorem scale_ok_any k i : (5<=k)%nat -> scaleOK (PL k (S i)) (czT k i) (8*k+64+8*i).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 set (X:=4^Z.of_nat k) in *.
 assert (X7:4^5<=X) by (unfold X;apply Z.pow_le_mono_r;lia). change (4^5) with 1024 in X7.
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
 { unfold X,T. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by (clear - K T T0 X X7;lia).
   rewrite (Z.mul_comm (Z.of_nat 8) (Z.of_nat k)),(Z.mul_comm (Z.of_nat 8) (Z.of_nat i)),!Z.pow_mul_r by (clear - K;lia).
   change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D.
 assert (E:((T*(256*X))^2)^4=2^64*(X^8*T^8)) by ring. rewrite E in Bq. clear E D M.
 set (B:=397*X+Z.of_N (lK k)+8+12*(Z.of_nat (PL k 1)+3)+17).
 pose proof (cz_abs k i B ltac:(unfold c2z,B;fold X;(clear - F G Q0 T T0 X X7;lia)) ltac:(unfold B;(clear - G T T0 X X7;lia))) as Ca.
 assert (E16:16^Z.of_nat i=T^2) by (unfold T;rewrite <-Z.pow_mul_r by (clear;lia);rewrite (Z.mul_comm (Z.of_nat i) 2),Z.pow_mul_r by (clear;lia);reflexivity). rewrite E16 in Ca.
 assert (X8:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;(clear - X X7;lia)).
 assert (T2:T<=T^2) by (rewrite <-(Z.pow_1_r T) at 1;apply Z.pow_le_mono_r;lia).
 assert (T8:T^2<=T^8) by (apply Z.pow_le_mono_r;(clear - T T0;lia)).
 set (c:=czT k i) in *. set (Q:=Z.of_nat (PL k (S i))) in *. set (Qa:=Z.of_nat (PL k 1)) in *.
 set (t2:=T^2) in *. set (t8:=T^8) in *. set (x8:=X^8) in *. set (q:=BQ y) in *.
 assert (W1:9*Q+20<=t8*(9*(Qa+3)+20)).
 { assert (A:T*(Qa+3)<=t8*(Qa+3)) by (apply Z.mul_le_mono_nonneg_r;(clear - F Q0 Qa T T0 T2 T8 X X7 t2 t8;lia)). clear - A Q Q0 Qa T T0 U X X7 t8;lia. }
 assert (W2:3*Z.abs c<=t8*(3*B)).
 { assert (A:t2*B<=t8*B) by (apply Z.mul_le_mono_nonneg_r;[unfold B;(clear - F G Q0 Qa T T0 X X7;lia)|exact T8]). clear - A B Ca T T0 X X7 c t2 t8;lia. }
 assert (W3:Z.abs (9*Q+20+3*c)<=t8*(9*(Qa+3)+20+3*B)) by (clear - W1 W2;lia).
 assert (W4:192*2048*2^64*x8+(9*(Qa+3)+20+3*B)<=2^128*x8).
 { unfold B. change (2^64) with 18446744073709551616. change (2^128) with 340282366920938463463374607431768211456.
   clear - X7 X8 F G Q0. lia. }
 assert (W5:t8*(192*2048*2^64*x8+(9*(Qa+3)+20+3*B))<=t8*(2^128*x8)) by (apply Z.mul_le_mono_nonneg_l;[clear - T0 T2 T8;lia|exact W4]).
 clearbody t8 x8 q c Q Qa B. clear - Bq W3 W5.
 change (2^64) with 18446744073709551616 in *. change (2^128) with 340282366920938463463374607431768211456 in *. nia.
Qed.
Lemma room_any k i : (5<=k)%nat -> (i<=k)%nat ->
 (2*(8*k+64+8*i)<=PbK k /\ 8*k+64+8*i<=PL k (S i))%nat.
Proof.
 intros K I. destruct (exponent_room k K) as [_ _]. pose proof (lK_Z k ltac:(lia)) as G.
 assert (H:128*Z.of_nat k<4^Z.of_nat k) by exact (lin3f62_scale.line_pow k K).
 pose proof (pl_grow k i) as Gr.
 split;[unfold PbK,P0K;lia|]. revert Gr. cbn [PL]. unfold Pnx,PK,P0K. lia.
Qed.
End lin3i43_lean.

Module lin3xw7_clock.
(* The date bound after a change of scale.
   Adding three to the date turns u -> 4*u+9 into multiplication by four.
   At depth i each elapsed step fixes 8*2^i digits. The same count pays
   for the toll test, the age of a row and its fee three dates earlier. *)
Import lin3e39_inst lin3e41_tow.
Local Open Scope nat_scope.
Definition dateOK k i u := 52*4^(k-4-i)<=u+3.
Theorem from_last k (U:nat->nat) :
 (forall i,U (S i)<=lin3e565_tail.thirdLength (U i)) ->
 49<=U (k-5) -> forall i,i+5<=k -> 52*4^(k-5-i)<=U i+3.
Proof.
 intros Step Last i I.
 assert (G:forall n j,49<=U (j+n) -> 52*4^n<=U j+3).
 { induction n as [|n IH];intros j L.
   - rewrite Nat.add_0_r in L. cbn [Nat.pow]. lia.
   - specialize (IH (S j)). rewrite Nat.add_succ_r in L. specialize (IH L).
     pose proof (Step j) as B. unfold lin3e565_tail.thirdLength in B.
     pose proof (Nat.Div0.mul_div_le (U j-9) 4). pose proof (Nat.pow_gt_lin_r 4 n ltac:(lia)).
     rewrite Nat.pow_succ_r'. lia. }
 apply G. replace (i+(k-5-i)) with (k-5) by lia. exact Last.
Qed.
Lemma at_row k j u : 52*4^(k-5-j)<=u+3 -> dateOK k (S j) u.
Proof. unfold dateOK. replace (k-4-S j) with (k-5-j) by lia. trivial. Qed.
Lemma date_low k i u : dateOK k i u -> 49<=u.
Proof. unfold dateOK. pose proof (Nat.pow_gt_lin_r 4 (k-4-i) ltac:(lia));lia. Qed.
Lemma elapsed k i u t : dateOK k i u -> u<=2*t+3 ->
 k+i+10<=2^i*t /\ (5<=k -> 8*k<=2^i*t).
Proof.
 unfold dateOK. intros D T. set (e:=k-4-i) in *.
 assert (K:k<=i+e+4) by (unfold e;lia).
 assert (Half:22*4^e<=t) by (pose proof (Nat.pow_gt_lin_r 4 e ltac:(lia));lia).
 assert (N:i+e<2^i*4^e).
 { replace (4^e) with (2^(2*e)) by (rewrite Nat.pow_mul_r;reflexivity).
   rewrite <-Nat.pow_add_r. pose proof (Nat.pow_gt_lin_r 2 (i+2*e) ltac:(lia)). lia. }
 pose proof (Nat.mul_le_mono_l _ _ (2^i) Half). lia.
Qed.
Lemma age k i u a : a<=4*k+20 -> dateOK k i u -> S a<=lin3e579_speed.speed i*(u-u/2).
Proof.
 intros A D. pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (elapsed k i u (u-u/2) D ltac:(lia))).
 unfold lin3e579_speed.speed. lia.
Qed.
Local Open Scope Z_scope.
Lemma lam_pow i : (4^Z.of_nat (8*2^i) | lamT i).
Proof.
 induction i as [|i [q IH]].
 - exists 1042441. reflexivity.
 - rewrite lin3e41_fin.lamT_S. unfold lin3e27_geo.lamNext. rewrite IH.
   replace (8*2^S i)%nat with (8*2^i+8*2^i)%nat by (cbn [Nat.pow];lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*lin3e27_geo.muL (q*4^Z.of_nat (8*2^i)))^2). ring.
Qed.
Local Open Scope nat_scope.
Theorem clear_after d r k i u v :
 5<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
 lin3e725_tag.plainRow d r -> dateOK k i u -> u<=v -> lin3f56_lean.clearOK d r v.
Proof.
 intros K I EP EL EK A D V. destruct (lin3i43_lean.room_any k i K I) as [Cap AP].
 pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (proj1 (elapsed k i u (u/2) D ltac:(lia))) as Digits.
 refine (lin3f57_clear.clear_fast d r (lin3i43_lean.czT k i) (8*k+64+8*i) (lin3e35_kap.PbK k)
   v (8*2^i) (u/2) A ltac:(rewrite EL;exact (lam_pow i)) _ Cap ltac:(rewrite EP;exact AP)
   ltac:(lia) ltac:(lia) ltac:(rewrite EP;exact (lin3i43_lean.scale_ok_any k i K))).
 intros t T. rewrite EL,EK. exact (lin3i43_lean.cz_residue k i t ltac:(lia) T).
Qed.
End lin3xw7_clock.
