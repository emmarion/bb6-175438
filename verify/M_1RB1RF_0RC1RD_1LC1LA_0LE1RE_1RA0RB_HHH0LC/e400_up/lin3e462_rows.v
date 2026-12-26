From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e35_kap lin3e322_limits lin3e324_norm lin3e227_upper lin3e9_unit lin3e257_measured lin3e257_gate lin3e316_cross.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz lin3e11_inv lin3e9_inv lin3e123_tg lin3e105_skel lin3e336_class lin3e38_lvl lin3e336_rows lin3e461_train lin3e461_class lin3b1_jump lin3e461_rows.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition band_marks P gs :=
 Forall (fun y=>inGZ y (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+5))) gs.
Lemma band_AP n : RegSz n -> AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. intros (Hn & E & _). rewrite (AP_closed n ltac:(lia)), kap_kapG, E. lia. Qed.
Lemma band_mark P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 0<=y<=AP P ->
 inGZ (Z.to_N (KR P+4-3*y))
   (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+5)).
Proof.
 intros R B M H. rewrite (KR_R P R). rewrite (band_AP P R) in H.
 pose proof (proj1 R). pose proof (L_A P R). pose proof (p4_large P ltac:(lia)).
 unfold inGZ,rN. rewrite <- (sized4 P 3 ltac:(lia)),<- (sized4 P 5 ltac:(lia)).
 change (2^3) with 8. change (2^5) with 32. split;lia.
Qed.
Lemma band_scale ka v xs r :
 let d:=lowD ka v in let P:=dP d in let x:=sizeR ka in
 (3<=ka)%nat -> residues d -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) ->
 8*x<=outR d r (length xs)-tollL P<16*x ->
 length (row_gaps d r xs)=length xs /\ band_marks P (row_gaps d r xs) /\ wide_end_ok P (row_pay d r xs).
Proof.
 intros d P x K (B & Lo & M) V F Fit J.
 destruct (train_bound ka v xs r (AP P) K V F Fit Fit) as (L & A & W).
 assert (R:RegSz P) by exact (regPL ka 1 K).
 unfold row_gaps,gapsOf. split;[rewrite length_map;exact L|]. split.
 - unfold band_marks. apply Forall_forall. intros y Y. apply in_map_iff in Y.
   destruct Y as [z [<- Z1]]. rewrite Forall_forall in A.
   destruct (A z Z1) as [Z2 [Z3 Z4]].
   exact (band_mark P z R B (M z Z2) (conj (Z.le_trans _ _ _ Lo Z3) Z4)).
 - exact (wide_end P _ R B (M _ W) J).
Qed.
