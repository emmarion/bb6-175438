(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e112_to_e216_room e210_to_e690_price e21_to_e196_balance e225_to_e226_exit e22_aend_to_aend e272_to_e424_suffix e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e424_to_e580_sound e482_to_e575_prices e508_to_e510_size e516_to_e581_gate e89_to_e493_accept e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e481_width.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition child_size ka := 2*S (PK ka)+2.
Import lin3e508_dist.
Lemma size_eq ka : 3<=ka ->
 (3*(8*Z.of_nat (child_size ka)+7)=736*p4 ka-139)%Z.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 unfold child_size,PK. rewrite p4_eq. lia.
Qed.
Theorem min_width ka k : 3<=ka ->
 ((8*N.of_nat (child_size ka)+7<=4^N.of_nat k)%N <-> ka+4<=k).
Proof.
 intro K. pose proof (size_eq _ K) as S.
 pose proof (radix_Z k).
 split.
 - intros H0. destruct (le_dec (ka+4) k);[assumption|].
   pose proof (compare_p4 k (ka+3) ltac:(lia)) as U.
   replace (ka+3) with (Datatypes.S (Datatypes.S (Datatypes.S ka))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
 - intro L. pose proof (compare_p4 (ka+4) k L) as U.
   replace (ka+4) with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S ka)))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
Qed.
End lin3e481_width.

Module lin3e531_accept.
Import lin3e9_inv lin3e508_dist lin3e93_sweep.
Lemma mod_price x y h :
 0<=x -> x mod mZ h=Z.of_N y mod mZ h ->
 (y<4^N.of_nat (S h))%N ->
 (Z.to_N x mod 4^N.of_nat (S h)=y)%N.
Proof.
 intros X E B. apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact X.
 rewrite <- (N.mod_small _ _ B) at 1.
 rewrite N2Z.inj_mod,radix_Z,p4_eq. exact E.
Qed.
Import lin3e229_hit.
Lemma hit_low P w b c u :
 (w<=P)%nat ->
 lin3e229_hit.hitY P b c u mod lin3e93_sweep.p4 w=(-15*Z.of_nat P-26-b-4*c) mod lin3e93_sweep.p4 w.
Proof.
 intro W. unfold lin3e229_hit.hitY. rewrite lin3e93_sweep.p4_eq.
 replace (4^Z.of_nat P) with (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w)
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w*(32+128*(u-b))-15*Z.of_nat P-26-b-4*c)
   with ((-15*Z.of_nat P-26-b-4*c)+(4^(Z.of_nat P-Z.of_nat w)*(32+128*(u-b)))*4^Z.of_nat w)
   by ring.
 rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
End lin3e531_accept.

Module lin3ex6_clear.
Import Znumtheory lin3e93_sweep lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e508_dist.
Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Definition wave ka B := (87+30*p4 ka)*B.
Definition fits (i t r:nat) (B:Z) : Prop :=
 (12<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ 1048576*Z.of_nat r<=p4 t /\ 1048576*powZ 10 i<=p4 t.
Lemma ten_pos i : 1<=powZ 10 i.
Proof. pose proof (powZ_pos 10 i ltac:(lia)). lia. Qed.
Theorem far_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> offsets a d -> -2<=g<=16 -> (t<=S j)%nat -> (j<=ka+r)%nat ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK (Tr & B1 & [b Eb] & Br & Rt & It) A G J1 J2.
 pose proof (ten_pos i) as T1.
 destruct (le_dec (S j) (2*r)) as [R|R].
 - apply (wide_gap ka i a d j t _ 0 K A ltac:(lia)).
   + exists (g*(87+30*p4 ka)*b). unfold wave. rewrite Eb. ring.
   + lia.
 - set (e:=Nat.min (S j) ka).
   assert (Ee:(r<=e /\ e<=S j /\ e<=ka /\ S j<=2*e+1)%nat) by (unfold e;lia).
   apply (wide_gap ka i a d j e _ (87*g*B) K A ltac:(lia)).
   + exists (30*g*p4 (ka-e)*B). unfold wave. rewrite (p4_split e ka ltac:(lia)). ring.
   + pose proof (scaled _ _ _ B G ltac:(lia)).
     pose proof (quad_le r e ltac:(lia)). pose proof (quad_le t e ltac:(lia)).
     pose proof (lin3e510_spans.scale_bound e ltac:(lia)). lia.
Qed.
End lin3ex6_clear.
