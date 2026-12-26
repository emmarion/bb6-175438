From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e197_turn lin3e93_sweep lin3e204_marker lin3e204_room lin3e38_lvk lin3e204_end lin3e208_marker lin3e116_abs lin3e208_gaps lin3e203_ret.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tsize p := 3+(S p+S (2*p+3)).
Definition payDb p := 32*(S p+S (2*p+3))+72.
Definition markV p I := (64*trv (S p) (I1of (shift0 I) p)+152)%Z.
Lemma grown p I : 10<=p -> (1000*p4 (S p)<=I)%Z ->
 (12*Z.of_nat (tsize p) + Z.of_nat (payDb p) <= markV p I)%Z.
Proof.
 intros H A. unfold markV,tsize,payDb.
 pose proof (trv_closed (S p) (I1of (shift0 I) p)) as T.
 replace (16^Z.of_nat (S p))%Z with (4^Z.of_nat (S p)*4^Z.of_nat (S p))%Z in T
  by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as B.
 rewrite p4_eq in A.
 set (z:=(4^Z.of_nat (S p))%Z) in *.
 assert (K:(z<=I1of (shift0 I) p)%Z).
 { unfold I1of,shift0. rewrite (p4S (S p)). fold z. destruct (Nat.even (bres I));lia. }
 pose proof (Z.mul_le_mono_nonneg_l z _ z ltac:(lia) K). pose proof (Z.mul_nonneg_nonneg z z ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma supply ka i x y :
 3<=ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka)) <= Z.of_nat y)%Z ->
 (power (tsize (P0K ka)) + Z.of_nat (payDb (P0K ka)) <= Z.of_nat (beyondDb ka i x y))%Z.
Proof.
 intros H A B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (PbK ka)) as L.
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as T. rewrite <-p4_eq in T.
 unfold beyondDb,gdead,endI,postI,backI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 assert (Q: (16*p4 (S (PbK ka)) <= power (tsize (P0K ka)))%Z).
 { replace (16*p4 (S (PbK ka)))%Z with (p4 (S (S (S (PbK ka))))) by (rewrite !base_scale;lia).
   rewrite p4_eq. unfold power,tsize,PbK. apply Z.pow_le_mono_r;lia. }
 unfold PbK,payDb in *. lia.
Qed.
