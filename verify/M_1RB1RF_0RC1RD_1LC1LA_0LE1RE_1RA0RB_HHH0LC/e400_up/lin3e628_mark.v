From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e233_mark lin3e0_fastphi lin3e116_abs lin3e213_train lin3e216_room lin3e233_middle lin3e233_word lin3e38_lvk lin3e82_word lin3e233_train lin3e17_val lin3e214_end lin3e233_end lin3e107_sweep lin3e51_sweepv lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wide_scales3 q p := (10<=p /\ p+4<=q /\ q+2<=3*p)%nat.
Lemma wide_spread3 q p : wide_scales3 q p ->
 100*Z.of_nat p<=p4 p /\ 100*Z.of_nat q<=p4 q /\ 256*p4 p<=p4 q.
Proof.
 intros (H & E).
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as J.
 rewrite !fourS in J. split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|].
 split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|lia].
Qed.
Lemma wide_mark3 q p I :
 wide_scales3 q p -> middle q I ->
 vmk (firstOdd q I) (6*lin3e0_fastphi.LpF (S p))=Some (firstOdd (S q) (firstValue I p)).
Proof.
 intros H (A & B).
 destruct (wide_spread3 _ _ H) as (P & Q & U). destruct H as (H & J).
 destruct (bres_spec I) as (a & _ & R).
 set (L:=lval [0%nat] q I).
 assert (W:I<=L<=I+3) by (unfold L,lval;change (hv [0%nat]) with 0;lia).
 set (G:=2*p4 (S (S p))-2).
 assert (Y:48*Z.of_nat q+40<=G) by (unfold G;rewrite !fourS;lia).
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF (S p))=G) by (unfold G;rewrite p4_eq;apply sixLz).
 assert (V: L+8<=p4 (S q)) by (rewrite fourS;lia).
 unfold firstOdd,vmk,firstValue. cbv zeta. fold L G. rewrite E.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Lemma wide_mark3_result q p I : wide_scales3 q p -> middle q I ->
 bres (firstValue I p)=2%nat /\ p4 q<=firstValue I p /\ firstValue I p<=9*p4 q.
Proof.
 intros H (A & B). destruct (wide_spread3 _ _ H) as (P & Q & U).
 unfold firstValue. split.
 - apply bres2. rewrite !fourS.
   destruct (Nat.even (bres I)).
   + replace (- (4*I+4-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-2)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
   + replace (- (4*I+28-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-8)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
 - destruct H as (H & J). rewrite !fourS. destruct (Nat.even (bres I));lia.
Qed.
Theorem wide_sweep3 q p I :
 wide_scales3 q p -> middle q I ->
 vtrain (firstOdd q I) (dtsN (S (S p)))=Some (firstOdd (z3 q p) (train3 p I)).
Proof.
 intros H M. rewrite dtsN_S. cbn [vtrain]. rewrite (wide_mark3 q p I H M).
 destruct (wide_mark3_result _ _ _ H M) as (R & L & _).
 destruct (wide_spread3 _ _ H) as (_ & _ & D).
 assert (A:thr p (lval [0%nat] (S q) (firstValue I p))=true).
 { apply thr_suff. rewrite <-p4_eq,fourS. unfold lval. rewrite R.
   change (hv [0%nat]) with 0. pose proof (four_pos p). lia. }
 unfold firstOdd. rewrite (vtrain_dts K1 (or_introl eq_refl) [0%nat] p (S q) _ R),A. reflexivity.
Qed.
Lemma wide_train3_range q p I : wide_scales3 q p -> middle q I ->
 let z:=z3 q p in let J:=train3 p I in
 bres J=2%nat /\ p4 z<=8*J /\ J<=3*p4 z.
Proof.
 intros H M z J. split;[apply bres_trv|].
 destruct (wide_mark3_result _ _ _ H M) as (_ & L & U).
 destruct (wide_spread3 _ _ H) as (_ & _ & D).
 pose proof (trv_formula (S p) (firstValue I p)) as E.
 fold (train3 p I) in E. fold J in E.
 unfold z,z3. rewrite p4plus. rewrite !fourS. rewrite fourS in E.
 pose proof (four_pos p).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) D).
 nia.
Qed.
Lemma wide_end3_price q p : wide_scales3 q p ->
 let z:=z3 q p in
 4*(mdZ (Z.of_nat z)+1)+12*Z.of_nat z+400<=p4 p /\ 16*p4 p<=p4 z.
Proof.
 intros (H & U) z. split.
 - pose proof (scale_square p H).
   assert (Z.of_nat z<=4*Z.of_nat p) by (unfold z,z3;lia).
   unfold mdZ. nia.
 - pose proof (compare_p4 (S (S p)) z ltac:(unfold z,z3;lia)) as A.
   rewrite !fourS in A. lia.
Qed.
Theorem wide_end3 q p I b : wide_scales3 q p -> middle q I -> p4 p<=Z.of_nat b ->
 vobjX (firstOdd q I) (OA (dtsN (S (S p))) (N.of_nat b))=Some (after3 q p I b).
Proof.
 intros H M F.
 change (match vtrain (firstOdd q I) (dtsN (S (S p))) with
   | Some v=>vend v true (N.of_nat b) | None=>None end=Some (after3 q p I b)).
 rewrite (wide_sweep3 q p I H M).
 destruct (wide_train3_range q p I H M) as (R & A & B).
 destruct (wide_end3_price _ _ H) as (E & D).
 set (z:=z3 q p) in *. set (J:=train3 p I) in *.
 set (L:=lval [0%nat] z J).
 assert (W:L=J+2) by (unfold L,lval;rewrite R;change (hv [0%nat]) with 0;lia).
 assert (X:0<=mdZ (Z.of_nat z)) by (unfold mdZ;nia).
 unfold firstOdd,vend,after3. cbv zeta. fold z J L. rewrite R.
 cbn [Nat.even]. change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 replace (Z.of_N (N.of_nat b)) with (Z.of_nat b) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
