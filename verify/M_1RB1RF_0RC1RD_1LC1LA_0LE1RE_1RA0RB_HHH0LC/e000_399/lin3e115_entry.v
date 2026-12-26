From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e36_resK lin3e83_law lin3e89_pop lin3e89_climb lin3e35_wok lin3e92_wok lin3e92_crossz.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert lin3e37_lean lin3e92_inv lin3e94_reg lin3e28_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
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
