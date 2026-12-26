From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_any lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e38_lvk lin3e208_marker lin3e116_abs lin3e197_turn lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition headI q g := Ew (W0 q)-Z.of_nat g.
Definition short_space q g :=
 (10<=q)%nat /\ 11<=Z.of_nat g /\ 4*Z.of_nat g<=p4 (S q).
Lemma short_value q g : short_space q g ->
 let I:=headI q g in
 12*Z.of_nat q+6<=I /\ I+11<=p4 (S q) /\
 7*p4 (S q)<=10*shift0 I /\ shift0 I<=p4 (S q).
Proof.
 intros (H & G & U) I. destruct (W0_facts q ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T. rewrite fourS in U,E |- *.
 unfold shift0,I,headI. destruct (Nat.even (bres (Ew (W0 q)-Z.of_nat g)));lia.
Qed.
Definition tailSize q := (S q+q)%nat.
Definition tailI q g := trv (S q) (shift0 (headI q g)).
Theorem short_train q g : short_space q g ->
 vtrain (K1,[0%nat],q,headI q g) (dtsN (S q)) =
 Some (K1,[0%nat],tailSize q,tailI q g).
Proof.
 intro F. destruct (short_value _ _ F) as (L & U & A & B).
 destruct F as (H & G & T).
 destruct q as [|p];[lia|].
 set (I:=headI (S p) g) in *.
 pose proof (lin3e38_lvk.p4_lin (S (S p)) ltac:(lia)) as K. rewrite <-p4_eq in K.
 rewrite dtsN_S. cbn [vtrain].
 rewrite (all_first _ _ p L U ltac:(rewrite <-p4_eq;lia)).
 assert (Hb:bres (I1of (shift0 I) p)=2%nat) by (apply bres2,bres_step).
 rewrite (vtrain_dts K1 (or_introl eq_refl) [0%nat] p (S (S p)) _ Hb).
 assert (R:thr p (lval [0%nat] (S (S p)) (I1of (shift0 I) p))=true).
 { apply thr_suff. unfold lval,I1of. cbn [hv]. rewrite <-!p4_eq.
   pose proof (base_scale p). lia. }
 rewrite R. unfold tailSize,tailI. fold I.
 replace (S p+S (S p))%nat with (S (S p)+S p)%nat by lia.
 change (trv (S (S p)) (shift0 I)) with
  (trv (S p) (4*shift0 I+6-2*4^Z.of_nat (S (S p)))).
 unfold I1of. replace (4*shift0 I+4-(2*4^Z.of_nat (S (S p))-2))
  with (4*shift0 I+6-2*4^Z.of_nat (S (S p))) by ring. reflexivity.
Qed.
