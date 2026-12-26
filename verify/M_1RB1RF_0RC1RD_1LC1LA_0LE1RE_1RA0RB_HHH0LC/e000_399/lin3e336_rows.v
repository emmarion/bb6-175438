From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e38_k2 lin3e324_norm lin3e259_block lin3e227_upper lin3e9_unit lin3e257_measured lin3e257_gate lin3e316_cross lin3e324_cost.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz lin3e336_prices lin3e336_train lin3e11_inv lin3e9_inv lin3e123_tg lin3e323_land lin3e336_class lin3e38_lvl lin3e223_place.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition marks_ok P gs :=
 Forall (fun y=>inGZ y (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5))) gs.
Definition end_ok P g :=
 inGZ g (3%nat,2^(2*Z.of_nat P+2),2^(2*Z.of_nat P+3)).
Definition row_gaps d r xs := gapsOf (dP d) (fresh_prefix d r xs).
Definition row_pay d r (xs:list Z) := Z.to_N (outR d r (length xs)-tollL (dP d)).
Definition residues d :=
 Z.of_nat (dP d) mod 4=0 /\ 0<=dlo d /\
 (forall y,y mod mZ (dh d)=dc d -> y mod 4=3).
Lemma res5 : residues (lowD 5 3).
Proof.
 split; [change (Z.of_nat (upperP 5) mod 4=0);vm_compute;reflexivity|]. split; [apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 10=c2K 5 -> y mod 4=3).
 assert (E:mZ 10=4194304) by (vm_compute;reflexivity).
 assert (F:c2K 5=3787427) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Lemma row_scale_ok ka v xs r :
 let d:=lowD ka v in let P:=dP d in let x:=sizeR ka in
 (3<=ka)%nat -> residues d -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) -> fits_before d r (length xs) (5*x) ->
 4*x<=outR d r (length xs)-tollL P<8*x ->
 length (row_gaps d r xs)=length xs /\ marks_ok P (row_gaps d r xs) /\ end_ok P (row_pay d r xs).
Proof.
 intros d P x K (B & Lo & M) V F Fit H J.
 destruct (row_train ka v xs r K V F Fit H) as (L & A & W).
 assert (R:RegSz P) by exact (regPL ka 1 K).
 unfold row_gaps,gapsOf. split;[rewrite length_map;exact L|]. split.
 - unfold marks_ok. apply Forall_forall. intros y Y. apply in_map_iff in Y.
   destruct Y as [z [<- Z1]]. rewrite Forall_forall in A.
   destruct (A z Z1) as [Z2 [Z3 Z4]].
   exact (row_mark P z R B (M z Z2) (conj (Z.le_trans _ _ _ Lo Z3) Z4)).
 - exact (row_end P _ R B (M _ W) J).
Qed.
Theorem six_rows i xs :
 let d:=lowD 5 3 in let r:=currentR 5 8 (196+i) in let P:=upperP 5 in
 (i<6)%nat -> length xs=lineR i -> valid_writes d xs -> Firstd d r xs ->
 length (row_gaps d r xs)=length xs /\ marks_ok P (row_gaps d r xs) /\ end_ok P (row_pay d r xs).
Proof.
 intros d r P I L V F. destruct (row_prices i I) as [H J].
 destruct (six_prices i I) as [Fit _]. rewrite <-L in Fit,H,J.
 exact (row_scale_ok 5 3 xs r ltac:(clear;lia) res5 V F Fit H J).
Qed.
