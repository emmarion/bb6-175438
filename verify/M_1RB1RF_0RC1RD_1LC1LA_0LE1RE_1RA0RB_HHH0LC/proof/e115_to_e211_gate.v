(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e21_to_e196_balance e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range.
From L3 Require lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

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
Theorem gate5 : EntryOKb 5 1 = true.
Proof.
 unfold EntryOKb, C0K, bandR, mwB, wcB, YzC, remT.
 rewrite (KR_val 5 ltac:(lia)). vm_cast_no_check (eq_refl true).
Qed.
Lemma expenses ka a : EntryOKb ka a = true ->
 bA15 ka a mod 15 = 0 /\ 0 <= roomK ka a + C0K ka a.
Proof.
 unfold EntryOKb. rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le. tauto.
Qed.
End lin3e211_gate.
