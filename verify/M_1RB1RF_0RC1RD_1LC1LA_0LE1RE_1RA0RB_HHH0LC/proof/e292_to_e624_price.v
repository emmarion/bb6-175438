(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e116_to_e208_marker e213_to_e220_choice e229_to_e233_mark e234_to_h08_back e246_to_i25_sizes e30_to_e40_chk e51_to_e93_frz
 e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_end.
Import lin3e93_frz lin3e107_cfold lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e38_lvk lin3e292_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition waitDb z := (32*z+72)%nat.
Definition extent (o:bool) z := if o then (3+z)%nat else (2+z)%nat.
Definition exitValue (o:bool) z J :=
 (if o then 64*J+152 else 16*J+16)-Z.of_nat (waitDb z).
Definition exitDb (o:bool) z J : sst :=
 (if o then KV else K1, headAt o,extent o z,exitValue o z J).
Lemma train_lower q p I :
 scales4 q p -> p4 q<=3*I ->
 bres (trv p I)=2%nat /\ p4 (p+q)<=4*trv p I.
Proof.
 intros S0a L. destruct (wake_space _ _ S0a) as (_ & D & _).
 pose proof (trv_formula p I) as E.
 assert (G:4<=p4 p) by (pose proof (scale_square p (proj1 S0a));nia).
 split;[destruct p;[destruct S0a;lia|apply bres_trv]|]. rewrite p4plus.
 assert (A:p4 p*p4 q<=p4 p*(3*I)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:p4 p*(64*p4 p)<=p4 p*p4 q) by (apply Z.mul_le_mono_nonneg_l;lia).
 ring_simplify in A. ring_simplify in C. ring_simplify in E. lia.
Qed.
Lemma finish_guard o z J :
 (20<=z)%nat -> bres J=2%nat -> p4 z<=4*J ->
 vend (lane o z J) false (N.of_nat (waitDb z))=Some (exitDb o z J) /\
 12*Z.of_nat (extent o z)<=exitValue o z J.
Proof.
 intros Z0 M A.
 pose proof (p4_lin z ltac:(lia)) as B. rewrite <-p4_eq in B.
 pose proof (lval_at o z J) as L.
 split.
 - unfold lane,vend. cbv zeta. rewrite M.
   replace (Z.of_N (N.of_nat (waitDb z))) with (Z.of_nat (waitDb z)) by lia.
   destruct o;cbn [tag Nat.even Nat.odd];unfold waitDb.
   all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
     rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity.
 - unfold extent,exitValue,waitDb;destruct o;lia.
Qed.
Theorem train_exit o q p I :
 let z:=(p+q)%nat in
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 StepOKC (lane o q I) (fbehind p (waitDb z)) (length (fbL p (waitDb z)))
     (exitDb o z (trv p I)) /\
 12*Z.of_nat (extent o z)<=exitValue o z (trv p I).
Proof.
 intros z H L C.
 pose proof (vtrainC_ok _ _ _ (train_after o q p I H L C)) as R. rewrite dts_dtsN in R.
 destruct (train_lower _ _ _ H L) as (B & A).
 destruct (finish_guard o z _ ltac:(unfold z;destruct H;lia) B A) as (V & T).
 split;[|exact T]. pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
End lin3e292_end.

Module lin3e292_choose.
Import lin3k_phi lin3e93_frz lin3e107_cfold lin3e213_train lin3e240_guard lin3e116_abs lin3e233_middle lin3e292_room lin3e292_train lin3e292_end
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition parity I := negb (Nat.even (bres I)).
Definition widthAt (o:bool) p := if o then S p else p.
Definition creditAt (o:bool) q p I :=
 if o then -2*I-34+8*p4 q-Z.of_nat (6*Lp (S p)-6)
 else 4*I+2-Z.of_nat (6*Lp p-3).
Definition heightAt o q p := (widthAt o p+S q)%nat.
Definition sizeAt o q p := extent o (heightAt o q p).
Definition score o q p I := exitValue o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Definition resultDb o q p I := exitDb o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Lemma train_ready o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 scales4 (S q) (widthAt o p) /\
 p4 (S q)<=3*creditAt o q p I /\
 (o=true -> Nat.even (bres (creditAt o q p I))=true).
Proof.
 intros S0a M.
 destruct (ranges _ _ _ S0a M) as (A & B & C & D & E & F & H).
 split;[destruct o;destruct (both_scales _ _ S0a) as (_ & J & K);assumption|].
 split;[unfold creditAt;rewrite fourS;destruct o;lia|].
 intros ->. destruct (bres_spec (creditAt true q p I)) as (d & T & L).
 unfold creditAt at 1 in T. cbv beta iota in T.
 destruct (bres (creditAt true q p I)) as [|[|[|[|b]]]];try reflexivity;lia.
Qed.
Theorem after_contact o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let t:=widthAt o p in let g:=waitDb (heightAt o q p) in
 StepOKC (lane o (S q) (creditAt o q p I)) (fbehind t g) (length (fbL t g)) (resultDb o q p I) /\
 12*Z.of_nat (sizeAt o q p)<=score o q p I.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (H & L & R).
 exact (train_exit o _ _ _ H L R).
Qed.
End lin3e292_choose.

Module lin3e624_price.
Import lin3e213_train lin3e214_end lin3e116_abs lin3e233_middle lin3e292_room lin3e292_choose lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition vLimit (o:bool) := if o then 2 else 3.
Definition vBill o q p I := trv (widthAt o p) (creditAt o q p I).
Lemma v_credit o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=creditAt o q p I in
 p4 w<=t /\ t+8*p4 w<=vLimit o*p4 (S q).
Proof.
 intros A M w t. destruct (ranges _ _ _ A M) as (_ & B & C & D & E & _ & L & H).
 unfold t,w,vLimit,creditAt,widthAt. destruct o;rewrite !fourS;lia.
Qed.
Theorem v_bill o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=vBill o q p I in let y:=heightAt o q p in
 4*p4 w<=t /\ t+4*p4 w<=vLimit o*p4 y.
Proof.
 intros A M w t y.
 destruct (v_credit o q p I A M) as (L & U).
 fold w in L,U. pose proof (trv_formula w (creditAt o q p I)) as T.
 unfold t,vBill. fold w.
 pose proof (four_pos w). pose proof (scale_square w ltac:(unfold w,widthAt;destruct A;destruct o;lia)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) U).
 unfold y,heightAt. fold w. rewrite p4plus.
 replace (vLimit o*(p4 w*p4 (S q))) with (p4 w*(vLimit o*p4 (S q))) by ring.
 assert (B:1000<=p4 w) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) B). lia.
Qed.
End lin3e624_price.
