From L3 Require Import e110_to_h08_path e111_to_e612_bound e184_to_e227_upper e259_to_i38_budget e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow
 e648_to_x93_return e697_to_h22_four e714_to_x04_gap e725_space_to_space f17_to_h93_rows.
(* The clock with the true power of four in lambda.
   lin3e726_digits.clock_digits fixes one base-4 digit of a row's value per unmarked date, using only 4 | lambda.  But lam2 = 2^16 * 1021^2 and
   lamT (i+1) = (l (4l-3))^2, so 4^(8*2^i) divides lamT i (lam_pow) and each date fixes 8*2^i digits. clear_fast / lean_fast: the facts of lin3f57_clear.clear_general and lin3i43_lean.lean_any under the weaker date premise
   8k+64+8i <= 8*2^i*s and 2*s <= u0 (and 3 <= u0): the a = 8k+64+8i digits that keep the value away from the toll need only s dates. *)
From L3 Require lin3e27_geo lin3e318_three lin3e35_kap.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require lin3e9_inv lin3e41_tow lin3b1_jump.
Import lin3e9_inv lin3e38_sz lin3e39_inst lin3e41_tow lin3e111_marg lin3e227_upper lin3e714_train lin3b1_jump lin3e659_bound lin3e664_prefix
 lin3e725_tag lin3e726_digits lin3f56_lean.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker.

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
 (2*a<=cap)%nat -> (a<=P)%nat -> (a<=v*s)%nat -> (2*s<=u0)%nat -> lin3f57_clear.scaleOK P c a ->
 lin3f56_lean.clearOK d r u0.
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

(* 4^(8*2^i) divides lamT i *)
Lemma lam_pow i : (4^Z.of_nat (8*2^i) | lamT i).
Proof.
 induction i as [|i [q IH]].
 - exists 1042441. reflexivity.
 - rewrite lin3e41_fin.lamT_S. unfold lin3e27_geo.lamNext. rewrite IH.
   replace (8*2^S i)%nat with (8*2^i+8*2^i)%nat by (cbn [Nat.pow];lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*lin3e27_geo.muL (q*4^Z.of_nat (8*2^i)))^2). ring.
Qed.

Theorem lean_fast d r k i (u0 s:nat) :
 (6<=k)%nat -> (i<=k)%nat -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> (8*k+64+8*i<=8*2^i*s)%nat -> (2*s<=u0)%nat -> (3<=u0)%nat ->
 lin3f56_lean.clearOK d r u0 /\ lin3f27_link.paidOK d r u0 /\ lin3f27_link.midOK d r u0 /\ lin3f27_link.leanOK d r u0.
Proof.
 intros K I EP EL EK A Rp As U0 U3. destruct (lin3i43_lean.room_any k i K I) as [Cap AP].
 assert (Cl:lin3f56_lean.clearOK d r u0).
 { refine (clear_fast d r (lin3i43_lean.czT k i) (8*k+64+8*i) (lin3e35_kap.PbK k) u0 (8*2^i) s A ltac:(rewrite EL;exact (lam_pow i)) _ Cap
     ltac:(rewrite EP;exact AP) As U0 ltac:(rewrite EP;exact (lin3i43_lean.scale_ok_any k i K))).
   intros t T. rewrite EL,EK. exact (lin3i43_lean.cz_residue k i t ltac:(lia) T). }
 exact (conj Cl (lin3f56_lean.lean_triple d r u0 A Rp U3 Cl)).
Qed.
