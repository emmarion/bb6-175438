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
(* A price with these low digits cannot be close to the toll. The
   leading coefficient 32b-3w is nonzero since b is a power of four. *)
Lemma clock_gap P x c a y :
  RegSz P -> (a<=P)%nat -> scaleOK P c a -> (y<=lin3e714_train.limit P)%nat ->
  (4^Z.of_nat a | x-c) ->
  64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Proof.
 intros L AP Sc Y [w W].
 destruct (pow4_div a P AP) as [b Bq].
 pose proof (L_A P L) as G. specialize (Sc y Y).
 unfold tollL. rewrite (UK_R P L).
 set (M:=4^Z.of_nat a) in *.
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*c)) by lia.
 set (z:=32*b-3*w) in *.
 assert (M0:0<=M) by (unfold M;apply Z.pow_nonneg;lia).
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(clear - M M0;lia) ltac:(clear - l z;lia)). lia.
 - assert (z<>0) by (intro N;rewrite N in E;lia).
   pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(clear - M M0;lia) ltac:(clear - H g z;lia)). lia.
Qed.
End lin3f57_clear.

Module lin3f62_scale.
Import lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e111_marg lin3e123_tg lin3e714_train lin3e39_inst lin3e42_fast.
Lemma line_pow k : (5<=k)%nat -> 128*Z.of_nat k<4^Z.of_nat k.
Proof. intro K. induction K as [|k K IH];[vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
End lin3f62_scale.

Module lin3i43_lean.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e111_marg lin3e123_tg lin3e714_train lin3f57_clear lin3e39_inst lin3e42_fast
 lin3f62_scale.
Theorem size_at k i : (3<=k)%nat -> 3*Z.of_nat (PL k i)+8=4^Z.of_nat i*(46*4^Z.of_nat k-8).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu. change (PL k 0) with (lin3e35_kap.PK k). change (4^Z.of_nat 0) with 1. lia.
 - change (PL k (S i)) with (lin3e20_zone.Pnx (PL k i)). unfold lin3e20_zone.Pnx. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem size_top k i : (3<=k)%nat -> Z.of_nat (PL k i)<=2^(2*(Z.of_nat k+Z.of_nat i)+4).
Proof.
 intro K. pose proof (size_at k i K) as E. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^4) with 16. rewrite Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i) ltac:(lia) ltac:(lia)).
 replace (4^Z.of_nat i*(46*4^Z.of_nat k-8)) with (46*(4^Z.of_nat k*4^Z.of_nat i)-8*4^Z.of_nat i) in E by ring.
 assert (0<=4^Z.of_nat k*4^Z.of_nat i) by (apply Z.mul_nonneg_nonneg;(clear - H H0;lia)). lia.
Qed.
(* The same small price controls clearance and the two exceptional
   fee bands. It grows by a factor of ten, while P grows by four. *)
Theorem price_cone k i : (4<=k)%nat ->
  let p := Z.of_nat (PL k (S i)) in
  19*p <= -3*cT k i <= p*p /\ 1000 <= p.
Proof.
  intro K. induction i as [|i IH]; intro p.
  - pose proof (size_at k 1 ltac:(lia)) as E. change (4^Z.of_nat 1) with 4 in E. fold p in E.
    cbn [cT]. unfold c2z. pose proof (lK_Z k ltac:(lia)) as L. set (u := 4^Z.of_nat k) in *.
    assert (U : 256 <= u) by (unfold u; change 256 with (4^4); apply Z.pow_le_mono_r; lia).
    assert (G : 2000*p <= p*p) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - cbv zeta in IH. cbn [cT].
    assert (E : p = 4*Z.of_nat (PL k (S i))+8).
    { unfold p. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. }
    rewrite E. lia.
Qed.
Theorem scale_ok_any k i : (4<=k)%nat -> scaleOK (PL k (S i)) (cT k i) (8*k+64+8*i).
Proof.
  intros K y Y. set (P := PL k (S i)) in *.
  pose proof (price_cone k i K) as C. cbv zeta in C. fold P in C.
  set (X := 4^Z.of_nat (k+i)).
  assert (B : Z.of_nat P <= 64*X).
  { pose proof (size_top k (S i) ltac:(lia)) as T. fold P in T.
    replace (2*(Z.of_nat k+Z.of_nat (S i))+4) with (6+2*Z.of_nat (k+i)) in T by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r in T by lia. exact T. }
  set (M := (512*X)^2).
  assert (U : Z.of_nat y+2 <= M).
  { unfold lin3e714_train.limit in Y. apply Nat2Z.inj_le in Y. rewrite Nat2Z.inj_pow in Y.
    change (Z.of_nat 2) with 2 in Y. unfold M.
    transitivity ((Z.of_nat (4*P+16)+1)^2); [clear - Y; nia|apply Z.pow_le_mono_l; lia]. }
  assert (A : Z.abs (9*Z.of_nat P+20+3*cT k i) <= M).
  { transitivity (Z.of_nat P * Z.of_nat P); [lia|]. unfold M. clear - B. nia. }
  assert (T : M <= M^4) by (rewrite <-(Z.pow_1_r M) at 1; apply Z.pow_le_mono_r; lia).
  assert (D : BQ y <= 2048*M^4).
  { eapply Z.le_trans; [apply BQ_poly|]. apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_l; lia]. }
  transitivity ((192*2048+1)*M^4); [lia|].
  replace (Z.of_nat (8*k+64+8*i)) with (64+Z.of_nat (k+i)*8) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. fold X. unfold M.
  rewrite <- Z.pow_mul_r, Z.pow_mul_l, Z.mul_assoc by lia. change (2*4) with 8.
  apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia|vm_compute; discriminate].
Qed.
Lemma pl_grow k i : (PL k 1+8*i<=PL k (S i))%nat.
Proof. induction i as [|i IH];[lia|]. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. Qed.
Lemma room_any k i : (5<=k)%nat -> (i<=k)%nat ->
 (2*(8*k+64+8*i)<=PbK k /\ 8*k+64+8*i<=PL k (S i))%nat.
Proof.
 intros K I. pose proof (lK_Z k ltac:(lia)) as G.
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
(* At depth i, u-j ordinary visits settle the low 8*2^i*(u-j) digits.
   Both the root and the upper rows use this bound at any marker j. *)
Lemma price_digits d r k i u j a :
  (3<=k)%nat -> LvD d -> dlam d=lamT i -> dkap d=kapT k i ->
  (j<=u)%nat -> (2*a<=lin3e35_kap.PbK k)%nat -> (a<=8*2^i*(u-j))%nat ->
  (4^Z.of_nat a | lin3e573_order.valueAt d r u j - cT k i).
Proof.
  intros K D L E J B G.
  pose proof (lin3f57_clear.clock_fast d r (cT k i) (lin3e35_kap.PbK k) (8*2^i) j a (u-j) u
    D ltac:(rewrite L; apply lam_pow) ltac:(intros t T; rewrite E,L; exact (res_tower k t i K T))
    ltac:(lia) B) as F.
  rewrite Nat.min_l in F by exact G. exact F.
Qed.
Local Open Scope nat_scope.
Lemma clear_mark d r k i u j y :
  5<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
  LvD d -> j<=u -> k+i+8<=2^i*(u-j) -> y<=lin3e714_train.limit (dP d) ->
  let x := lin3e573_order.valueAt d r u j in
  (64*lin3e111_marg.BQ y<=x-lin3e227_upper.tollL (dP d) \/
   64*lin3e111_marg.BQ y<=lin3e227_upper.tollL (dP d)-x)%Z.
Proof.
  intros K I P L E D J G Y x. destruct (lin3i43_lean.room_any k i K I) as [Cap AP].
  apply (lin3f57_clear.clock_gap _ x (cT k i) (8*k+64+8*i)).
  - rewrite P. apply lin3e38_lvl.regPL. lia.
  - rewrite P. exact AP.
  - rewrite P. apply lin3i43_lean.scale_ok_any. lia.
  - exact Y.
  - apply (price_digits d r k i u j); try assumption; lia.
Qed.
Lemma clear_from d r k i u0 :
  5<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
  lin3e725_tag.plainRow d r -> k+i+8<=2^i*(u0/2) -> lin3f56_lean.clearOK d r u0.
Proof.
  intros K I P L E A G u y p x U Y. pose proof (proj1 A) as V.
  pose proof (proj1 (lin3e664_prefix.usable d r u V)) as B.
  pose proof (Nat.Div0.mul_div_le u 2).
  apply (clear_mark d r k i u (lin3e659_bound.wideMarker d r u) y K I P L E (proj1 V)); [lia| |exact Y].
  eapply Nat.le_trans; [exact G|]. apply Nat.mul_le_mono_l.
  pose proof (Nat.Div0.mul_div_le u0 2). lia.
Qed.
Theorem clear_after d r k i u v :
 5<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
 lin3e725_tag.plainRow d r -> dateOK k i u -> u<=v -> lin3f56_lean.clearOK d r v.
Proof.
  intros K I P L E A D V. apply (clear_from d r k i v K I P L E A).
  pose proof (Nat.div_mod_eq v 2). pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
  pose proof (proj1 (elapsed k i u (v/2) D ltac:(lia))). lia.
Qed.
End lin3xw7_clock.
