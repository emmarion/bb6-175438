From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e9_unit lin3e17_word.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition hbOfh (h : nat) : bool := Nat.eqb h 0.
Lemma hdd_hbOfh h : h <= 1 -> hdd (hbOfh h) = h.
Proof. destruct h as [|[|h]]; cbn; intros; lia. Qed.
Lemma regP_phiO q h Z : okG Z -> length Z = q -> (1 <= idx Z)%N -> h <= 1 ->
  regP [h] Z = enc (phiO q (N.to_nat (stOf q (hbOfh h) (idx Z)))) /\ (stOf q (hbOfh h) (idx Z) <= 2 * LpN q)%N.
Proof.
  intros HZ HL H1 Hh. destruct (okG_blk Z HZ) as (_ & Hlt & _). rewrite HL in Hlt.
  destruct (reg_phi q (hbOfh h) Z HZ HL H1) as [E _]. destruct (phiFN_O q (stOf q (hbOfh h) (idx Z))) as [E2 _].
  rewrite E2 in E. split.
  - rewrite E. unfold reg, regP. rewrite (hdd_hbOfh h Hh). reflexivity.
  - exact (proj2 (proj2 (proj2 (stOf_spec q (hbOfh h) (idx Z) Hlt H1)))).
Qed.
