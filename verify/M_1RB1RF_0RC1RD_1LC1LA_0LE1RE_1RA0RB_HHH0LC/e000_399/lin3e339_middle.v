From L3 Require lin3e11_inv lin3e227_upper lin3e257_gate lin3e316_blocks lin3e316_cross lin3e316_place lin3e316_wide lin3e319_cut lin3e321_band lin3e336_class lin3e336_rows lin3e336_train lin3e38_lvl lin3e38_sz lin3e38_up lin3e40_l3 lin3e41_fin lin3e41_tow lin3e9_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e321_band lin3e257_gate lin3e316_cross.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_upper lin3e319_cut lin3e336_class lin3e336_rows lin3e316_blocks lin3e316_place lin3e316_wide lin3e336_train lin3e40_l3 lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition next_marks d r j := gapsOf (dP d) (map (outR d r) (seq 0 j)).
Definition next_pay d r j := Z.to_N (outR d r j-tollL (dP d)).
Lemma partial_scale d r st j :
 let P:=dP d in let x:=4^Z.of_nat P in
 RegSz P -> residues d -> LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> place_guard d r j ->
 fits_before d r j (5*x) -> 4*x<=outR d r j-tollL P<8*x ->
 marks_ok P (next_marks d r j) /\ end_ok P (next_pay d r j).
Proof.
 intros P x R (B & Lo & M) D W A F J Guard H U.
 destruct (wide_prefix d st r j D W A F J (proj1 Guard)) as (_ & V & Len & E).
 assert (T:length (firstn j (rsOf st))=j) by (rewrite firstn_length;lia).
 assert (C:Forall (fun z=>z<=5*x) (written d r st j)).
 { exact (cap_fresh d r (firstn j (rsOf st)) _ (proj1 (proj2 D)) V
    (eq_trans Len (eq_sym T)) ltac:(rewrite T;exact H)). }
 split.
 - unfold next_marks,marks_ok,gapsOf. rewrite <- (writes_exact _ _ _ _ D A F J).
   destruct V as (Res & Range & _). rewrite Forall_forall in Res,Range,C |- *.
   intros g Y. apply in_map_iff in Y. destruct Y as [z [<- Z1]].
   exact (row_mark P z R B (M z (Res z Z1)) (conj (Z.le_trans _ _ _ Lo (proj1 (Range z Z1))) (C z Z1))).
 - exact (row_end P _ R B (M _ E) U).
Qed.
Lemma res_middle : residues row5.
Proof.
 split;[change (Z.of_nat (PL 5 2) mod 4=0);vm_compute;reflexivity|].
 split;[apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 12=c3h 5 -> y mod 4=3).
 assert (E:mZ 12=67108864) by (vm_compute;reflexivity).
 assert (F:c3h 5=64170367) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Local Open Scope Z_scope.
Lemma middle_scale ka a b c r st j :
 let d:=d3K ka a b c in let P:=PL ka 2 in let x:=unit_size ka in
 (3<=ka)%nat -> residues d -> LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> place_guard d r j ->
 fits_before d r j (5*x) -> 4*x<=outR d r j-tollL (dP d)<8*x ->
 marks_ok P (next_marks d r j) /\ end_ok P (next_pay d r j).
Proof.
 intros d P x K B D. exact (partial_scale d r st j (regPL ka 2 K) B D (wide_middle ka a b c K)).
Qed.
Local Opaque outR lin3e313_five.middle_cash InvLd Firstd next_pay next_marks.
