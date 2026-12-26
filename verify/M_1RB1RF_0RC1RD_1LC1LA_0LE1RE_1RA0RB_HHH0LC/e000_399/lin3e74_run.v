From L3 Require lin3e17_law lin3e23_end lin3s2_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma na0 : (lNA lv3 <=? WB (lp lv3) - 2) && (Z.of_N (lgSB lv3) <=? 16 ^ Z.of_nat (lp lv3)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma na_seq n : lNA (seqL n) <= WB (lp (seqL n)) - 2.
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [H _]. apply Z.leb_le in H. exact H.
  - cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lNA lp]; lia.
Qed.
Lemma pw2_L q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma gsb_seq n : Z.of_N (lgSB (seqL n)) <= 16 ^ Z.of_nat (lp (seqL n)).
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
  - destruct (memo_seq_closed (S n)) as (_ & HN & HL & _).
    assert (E : Z.of_N (lgSB (seqL (S n))) = Z.of_N (Z.to_N (lin3s2_train.pw2 (S (lp (seqL (S n)))) + 1200 * aL (S (S n)) + 676))).
    { cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lgSB lp];
        replace (S (4 * lp (seqL n) + 10)) with (4 * lp (seqL n) + 11)%nat by lia; reflexivity. }
    rewrite E, pw2_L.
    pose proof (lev_L4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as L4.
    pose proof (P4_L (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PL.
    pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QG.
    pose proof (P4_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PG.
    pose proof (lev_am (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Am.
    pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as A4.
    pose proof (lev_pa (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Pa.
    assert (AP : 3 * aL (S (S n)) + 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (rewrite A4; apply Z.pow_le_mono_r; lia).
    pose proof (lin3e17_law.LpN_Z (S (lp (seqL (S n))))) as E2. fold (LN_ (S (lp (seqL (S n))))) in E2.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
    set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
    set (l1 := LN_ (S (lp (seqL (S n))))) in *. set (l0 := LN_ (lp (seqL (S n)))) in *. set (aa := aL (S (S n))) in *.
    set (p4s := 4 ^ Z.of_nat (S (lp (seqL (S n))))) in *. clearbody qq pp l1 l0 aa p4s. lia.
Qed.
Section Run.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation K := (KfL (lp (seqL n))).
Theorem G0_seq : lin3e23_end.G0Z p K (S n + 2) = 6 * LN_ p - 298 * aL (S n) - 122.
Proof. exact (G0_val (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)). Qed.
End Run.
