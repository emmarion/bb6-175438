From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tailV p J :=
 (-J+3+p4 (S (tsize p)))/2-(2*p4 (wide p)-2).
Definition windowV p J :=
 bres J=1%nat /\
 997*p4 (S (wide p))<=J<=p4 (S (tsize p))-500*p4 (S (wide p)).
Lemma square_room p : (10<=p)%nat ->
 let q:=Z.of_nat (tsize p) in
 8*(mqZ q+1)+24*q+64<=p4 (wide p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (wide p) ltac:(unfold wide;lia)) as T.
 unfold mqZ,q,tsize. unfold wide in *. repeat (progress (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *)).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_turn p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=p4 (S (wide p)) in
 vmk (KV,[0%nat],q,J) (N.of_nat (6*Lp (wide p-1)))=Some (K1,[],q,tailV p J) /\
 Nat.even (bres (tailV p J))=true /\
 248*z<=tailV p J<=2*p4 q-498*z.
Proof.
 intros H (B & L & U) q z.
 pose proof (square_room _ H) as R. cbv zeta in R. fold q in R. assert (Zeq:z=4*p4 (wide p)) by apply fourS.
 pose proof (four_pos (S (wide p))) as A. fold z in A,L,U. fold q in U.
 assert (M:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 assert (G:Z.of_N (N.of_nat (6*Lp (wide p-1)))=2*p4 (wide p)-2).
 { pose proof (p4_Lp (wide p-1)) as M1. replace (S (wide p-1)) with (wide p) in M1 by (unfold wide;lia). lia. }
 split.
 - unfold vmk,lval. rewrite B,G. cbn [hv]. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1.
   repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
   reflexivity.
 - unfold tailV. fold q z. rewrite fourS in U |- *.
   destruct (bres_spec J) as (a & D & _). rewrite B in D. change (Z.of_nat 1) with 1 in D.
   split;[|lia]. destruct (bres_spec ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as (b & E & F).
   destruct (bres ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as [|[|[|[|t]]]];try reflexivity;lia.
Qed.
