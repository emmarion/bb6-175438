(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e26_to_e485_digits e27_to_e28_merge e33_to_e115_p10 e36_to_e78_old e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e115_entry.
Import lin3b1_jump lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e89_pop lin3e89_climb lin3e35_wok lin3e92_wok lin3e92_crossz Znumtheory
 Zpow_facts lin3e28_cert lin3e37_lean lin3e92_inv lin3e94_reg lin3e28_merge.
Local Open Scope Z_scope.
Definition i4K (ka a : nat) : nat := (i0K ka + a)%nat.
Definition i6K (ka a : nat) : nat := (i0K ka + (a + 2))%nat.
Definition i8K (ka a : nat) : nat := (i0K ka + (a + 4))%nat.
Definition i10K (ka a : nat) : nat := (i0K ka + (a + 6))%nat.
Definition C0K (ka a : nat) : Z := bA15 ka a / 15 + (8 * Z.of_N (LpN (PK ka)) - 3 * Z.of_nat (PK ka) - 4).
Definition YzC (ka a : nat) : Z :=
  AvK ka * remT ka (i10K ka a) 3 - (AvK ka + 1) * remT ka (i6K ka a) 2 - 4 * remT ka (i8K ka a) 2 + 32 * m4K ka - 15 * Z.of_nat (PK ka) - 26.
Definition vOKh (ka i j : nat) : bool := 2 * Z.of_nat (hK ka) + 2 <=? 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Definition vOKs (ka i j : nat) : bool := 2 * Z.of_nat (hS ka) + 2 <=? 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Definition mwB (ka a : nat) : bool :=
  mwin true (PK ka) (ka + 4) (hK ka)
    (Z.to_N ((12 * Z.of_nat (PK ka) + 16 + 4 * (remT ka (i6K ka a) 2 mod 4 ^ Z.of_nat (S (hK ka)))) mod 4 ^ Z.of_nat (S (S (hK ka))))).
Definition wcB (ka a : nat) : bool := winC (2 * S (PK ka) + 2) (ka + 4) (ka + 4) 0 (Z.to_N (YzC ka a) mod 4 ^ N.of_nat (S (ka + 4))).
Definition bandR (ka i j : nat) : bool := 12 * Z.of_nat (PK ka) + 16 + 4 * remT ka i j <=? m4K ka.
Definition EntryOKb (ka a : nat) : bool :=
  (bA15 ka a mod 15 =? 0) && (0 <=? C0K ka a) && (0 <=? roomK ka a + C0K ka a) &&
  (0 <=? tok1 ka (i4K ka a) - 2 - roomK ka (a + 2)) && vOKs ka (i6K ka a) 2 && (capK ka <=? tokJ ka (i6K ka a) 2) && bandR ka (i6K ka a) 2 && mwB ka a &&
  (0 <=? tok1 ka (i6K ka a) - 2 - roomK ka (a + 4)) && vOKh ka (i8K ka a) 2 && (capK ka <=? tokJ ka (i8K ka a) 2) &&
  vOKh ka (i10K ka a) 3 && (capK ka <=? tokJ ka (i10K ka a) 3) && bandR ka (i10K ka a) 3 &&
  (0 <=? YzC ka a) && (2 * YzC ka a <=? m5K ka) && wcB ka a.
Section Entry.
Variable (ka:nat).
Hypothesis Hk : (3 <= ka)%nat.
Lemma vOKh_ok i j : vOKh ka i j = true -> valOKh ka i j.
Proof. unfold vOKh, valOKh. intro H. apply Z.leb_le in H. exact H. Qed.
Lemma vOKs_ok i j : vOKs ka i j = true -> valOK ka i j.
Proof. unfold vOKs, valOK. intro H. apply Z.leb_le in H. exact H. Qed.
Lemma bandR_ok i j : (2 <= j)%nat -> expOK i j -> bandR ka i j = true -> bandT ka i j.
Proof.
  unfold bandR, bandT. intros Hj Hv H. apply Z.leb_le in H.
  pose proof (tok_div3 ka Hk i j Hj Hv) as E. lia.
Qed.
End Entry.
End lin3e115_entry.

Module lin3e211_gate.
Import lin3e115_entry lin3e92_inv lin3e89_climb lin3e89_pop.
Local Open Scope Z_scope.
Theorem gate5 : EntryOKb 5 1 = true.
Proof.
 unfold EntryOKb, C0K, bandR, mwB, wcB, YzC, remT.
 rewrite (KR_val 5 ltac:(lia)). vm_compute. reflexivity.
Qed.
Lemma expenses ka a : EntryOKb ka a = true ->
 bA15 ka a mod 15 = 0 /\ 0 <= roomK ka a + C0K ka a.
Proof.
 unfold EntryOKb. rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le. tauto.
Qed.
End lin3e211_gate.

Module lin3e219_place.
Import lin3e115_entry lin3e89_pop lin3e92_crossz lin3e83_law lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma entry8 ka a : 3<=ka -> EntryOKb ka a=true ->
 (0<=tok1 ka (i6K ka a)-2-roomK ka (a+4))%Z /\
 valOK ka (i8K ka a) 2 /\ (capK ka<=tokJ ka (i8K ka a) 2)%Z /\
 (0<=remT ka (i8K ka a) 2)%Z.
Proof.
 intros K T. unfold EntryOKb in T.
 rewrite !Bool.andb_true_iff,!Z.leb_le in T.
 assert (V:valOKh ka (i8K ka a) 2) by (apply vOKh_ok;tauto).
 assert (C:(capK ka<=tokJ ka (i8K ka a) 2)%Z) by tauto.
 split;[tauto|]. split;[apply (valOKh_valOK ka K _ _ V)|].
 split;[exact C|].
 destruct (remT_range ka K (i8K ka a) 2 (le_n 2)
    ltac:(unfold expOK,valOKh in *;lia) C) as [H _]. lia.
Qed.
End lin3e219_place.

Module lin3e220_front.
Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e89_pop lin3e92_crossz lin3e83_law lin3e92_inv lin3e89_climb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_gap ka nn b :
 (3<=ka)%nat -> fitsK ka nn -> (b+4<=nn)%nat ->
 let i:=i6K ka b in
 valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 exists g, tok1 ka (i4K ka b)-2=Z.of_nat g+roomK ka (b+2) /\
  15*remT ka i 2=15*Z.of_nat g-bA15 ka (b+2).
Proof.
 intros K F J i V C.
 pose proof (tok2_first ka nn K F b J) as X. fold (i6K ka b) in X. fold i in X.
 pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold expOK,valOK in *;lia)) as T.
 destruct (arr_vals ka nn (b+2) K F ltac:(lia)) as (s & n & _ & _ & _ & A & _).
 destruct (land_reg ka K i 2 (le_n 2) V C (remT ka i 2) ltac:(lia)) as (Y & _).
 exists (Z.to_nat (tok1 ka (i4K ka b)-2-roomK ka (b+2))).
 unfold i4K. lia.
Qed.
Definition permit3 ka i :=
 valOKh ka i 3 /\ capK ka<=tokJ ka i 3 /\ bandR ka i 3=true.
Lemma entry10 ka a : EntryOKb ka a=true ->
 capK ka<=tokJ ka (i8K ka a) 2 /\ permit3 ka (i10K ka a).
Proof.
 intro E. unfold EntryOKb in E. do 3 (apply andb_prop in E as [E _]).
 apply andb_prop in E as [E B]. apply andb_prop in E as [E C].
 apply andb_prop in E as [E V]. apply andb_prop in E as [_ A].
 apply Z.leb_le in A,C. exact (conj A (conj (vOKh_ok _ _ _ V) (conj C B))).
Qed.
Lemma prepare3 ka i : (3<=ka)%nat -> permit3 ka i ->
 valOK ka i 2 /\ capK ka<=tokJ ka i 2 /\ valOK ka i 3.
Proof.
 intros K (H & C & _).
 pose proof (valOKh_valOK ka K i 3 H) as V.
 pose proof (valOK_i ka K i 3 ltac:(lia) V).
 pose proof (tokJ_anti ka i 2 3 ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold valOK in *. lia.
Qed.
End lin3e220_front.

Module lin3e221_blocks.
Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e92_crossz lin3e83_law lin3e115_e2.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition values ka i t := tok1 ka i :: map (tokJ ka i) (seq 2 t).
Definition blocks ka i t := rev (map Z.to_N (values ka i t)).
Definition enables ka i t :=
 valOK ka i (2+t) /\ (capK ka <= tokJ ka i (2+t))%Z.
Definition token_floor ka i t :=
 (6<=tok1 ka i)%Z /\ forall j, 2<=j<=1+t -> (capK ka<=tokJ ka i j)%Z.
Lemma more_block ka i t :
 blocks ka i (S t)=Z.to_N (tokJ ka i (2+t))::blocks ka i t.
Proof.
 unfold blocks. replace (values ka i (S t)) with (values ka i t++[tokJ ka i (2+t)]) by (unfold values; rewrite seq_S,map_app; reflexivity).
 rewrite map_app,rev_app_distr. cbn [map rev app]. reflexivity.
Qed.
Lemma generated_blocks ka i t Bs y :
 map Z.of_N (rev Bs)++[Z.of_N y]=values ka i t ->
 y::Bs=blocks ka i t.
Proof.
 intro D. unfold blocks. rewrite <-D,map_app,map_map.
 replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs).
 - rewrite rev_app_distr,rev_involutive. cbn [rev map app]. rewrite N2Z.id. reflexivity.
 - symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Lemma decode_blocks ka i t : 3<=ka -> token_floor ka i t ->
 let X:=Z.to_N (tok1 ka i) in
 let Xs:=map Z.to_N (map (tokJ ka i) (seq 2 t)) in
 Forall (fun x=>(2<=x)%N) (X::Xs) /\ Z.of_N X=tok1 ka i /\
 map Z.of_N Xs=map (tokJ ka i) (seq 2 t).
Proof.
 intros K (A & T) X Xs. pose proof (capK_big ka K) as LB.
 assert (L:forall z, In z (map (tokJ ka i) (seq 2 t)) -> (4098<=z)%Z).
 { intros z H. apply in_map_iff in H as (j & <- & I). apply in_seq in I.
   specialize (T j ltac:(lia)). lia. }
 split.
 - constructor;[unfold X;lia|]. apply Forall_forall. intros x H.
   apply in_map_iff in H as (z & <- & H). specialize (L _ H). lia.
 - split;[unfold X;lia|]. unfold Xs. rewrite map_map.
   rewrite <- (map_id (map (tokJ ka i) (seq 2 t))) at 2.
   apply map_ext_in. intros x H. specialize (L _ H). lia.
Qed.
Lemma enable_down ka i t j :
 3<=ka -> enables ka i t -> 2<=j<=2+t ->
 valOK ka i j /\ (capK ka<=tokJ ka i j)%Z.
Proof.
 intros K (V & C) H.
 pose proof (valOK_i ka K i (2+t) ltac:(lia) V).
 pose proof (tokJ_anti ka i j (2+t) ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[unfold valOK in *;lia|lia].
Qed.
Lemma floor_out ka nn b t : 3<=ka -> fitsK ka nn -> b+4<=nn ->
 enables ka (i6K ka b) t -> token_floor ka (i6K ka b) (S t).
Proof.
 intros K F J V. split.
 - pose proof (tok1_ge ka nn K F (b+2) ltac:(lia)). unfold i6K. lia.
 - intros j H. apply (proj2 (enable_down _ _ _ j K V ltac:(lia))).
Qed.
End lin3e221_blocks.

Module lin3e362_gate.
Import Individual62 lin3e89_pop lin3e83_law lin3e92_crossz lin3e115_entry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition can_enter ka a :=
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2) /\
 valOK ka (i6K ka a) 2 /\ capK ka<=tokJ ka (i6K ka a) 2.
End lin3e362_gate.
