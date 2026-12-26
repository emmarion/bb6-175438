From L3 Require lin3e136_fs.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e93_sweep lin3e107_cfold lin3e111_marg lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain lin3e714_reserve lin3f07_parent lin3f07_class lin3f10_guard.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_pos q : 0 < p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
Lemma p4_next q : p4 (S q) = 4 * p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma endGap_high r X kd hd y b st :
  rOK r -> 0 <= X -> lin3e714_reserve.margin r X kd hd y b st -> endGap st <= 8 * p4 y.
Proof.
  intros R HX (F & m & M & B). destruct st as [[[k Hd] q] Iv].
  cbn in F. destruct F as (-> & _ & -> & _).
  assert (K : 0 <= keep kd X) by (unfold keep; destruct (isV kd); lia).
  pose proof (p4_pos y) as P. pose proof (p4_next y) as S4.
  unfold rOK in R. unfold zl in B. unfold Mg in M.
  destruct Hd as [|h [|h2 t]].
  - assert (Mp : 0 < m - keep kd X) by nia.
    destruct kd; cbn [endGap]; lia.
  - destruct M as (Hh & M).
    assert (Mp : 0 < m - keep kd X) by nia.
    assert (Hn : 0 <= Z.of_nat h * (4 * p4 y)) by nia.
    destruct kd; cbn [endGap lin3e136_fs.tofs]; rewrite S4; lia.
  - contradiction.
Qed.
Definition entryK (m : nat) : Z :=
  let u := lin3e91_chain.Fb1R m in
  Z.of_nat (2 + clS (scE m u) (WcE m) + GE m u) - 3 + kEB m u
  - 21 - 8 * Z.of_nat (Lp (qE m)) - 4 * Z.of_nat (qE m) - costL m u.
Lemma gap_split m len st :
  ggR m (lin3e91_chain.Fb1R m) len st - costL m (lin3e91_chain.Fb1R m)
  = Z.of_nat len + endGap st + entryK m.
Proof.
  unfold ggR, entryK. cbv zeta. rewrite Nat2Z.inj_add. ring.
Qed.
Lemma tonat_pos (G : nat) D : G = Z.to_nat D -> 0 < Z.of_nat G -> Z.of_nat G = D.
Proof. lia. Qed.
