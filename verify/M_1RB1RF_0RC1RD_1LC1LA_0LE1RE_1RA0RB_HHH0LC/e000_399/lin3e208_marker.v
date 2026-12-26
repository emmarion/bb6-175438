From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e17_val.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e116_abs.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shift0 (I:Z) := I + (if Nat.even (bres I) then 0 else 6).
Lemma all_first q I p :
  12 * Z.of_nat q + 6 <= I -> I + 11 <= p4 (S q) ->
  48 * Z.of_nat q + 40 <= 2 * 4 ^ Z.of_nat (S (S p)) - 2 ->
  vmk (K1,[0%nat],q,I) (6 * lin3e0_fastphi.LpF (S p)) =
   Some (K1,[0%nat],S q,I1of (shift0 I) p).
Proof.
 intros A B C. unfold vmk,lval,shift0,I1of. cbn [hv]. rewrite sixLz.
 destruct (bres_spec I) as (d & D & H).
 destruct (bres I) as [|[|[|[|t]]]]; [| | | |lia];
 cbn [Nat.even];
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;
 cbn [andb]; f_equal; f_equal; lia.
Qed.
Theorem all_train q Iv p (g:N) :
  12 * Z.of_nat q + 6 <= Iv -> Iv + 11 <= p4 (S q) ->
  48 * Z.of_nat q + 40 <= 2 * 4 ^ Z.of_nat (S (S p)) - 2 ->
  8 * 4 ^ Z.of_nat (S p) + 15 * (Z.of_nat (S p + S q) + 8) <= 15 * lval [0%nat] (S q) (I1of (shift0 Iv) p) ->
  32 * Z.of_nat (S p + S q) + 72 <= Z.of_N g ->
  vobj (K1,[0%nat],q,Iv) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S q))%nat,64 * trv (S p) (I1of (shift0 Iv) p) + 152 - Z.of_N g).
Proof.
  intros A B C HT Hg. cbn [vobj]. rewrite dtsN_S. cbn [vtrain]. rewrite (all_first q Iv p A B C).
  set (Hd := [0%nat]) in *. set (I := shift0 Iv) in *.
  assert (Hb1 : bres (I1of I p) = 2%nat) by (apply bres2, bres_step).
  rewrite (vtrain_dts K1 (or_introl eq_refl) Hd p (S q) _ Hb1).
  assert (Hp : 0 <= Z.of_nat (S p + S q)) by lia.
  rewrite (thr_suff p (lval Hd (S q) (I1of I p)) ltac:(lia)).
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (HLe : Z.of_nat (S p + S q) + 8 <= lval Hd (S p + S q) (trv (S p) (I1of I p))).
  { rewrite E16 in EL. revert EL HT Ha Hp. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of I p)),
      (lval Hd (S p + S q) (trv (S p) (I1of I p))), (Z.of_nat (S p + S q)). clear. intros a L1 L2 n EL HT Ha Hp. nia. }
  unfold vend. rewrite (bres_trv p (I1of I p)). cbn [Nat.even].
  assert (E1 : (Z.of_nat (S p + S q) + 4 * Z.of_nat 2 <=? lval Hd (S p + S q) (trv (S p) (I1of I p))) = true)
    by (apply Z.leb_le; change (Z.of_nat 2) with 2; lia).
  assert (E2 : (32 * Z.of_nat (S p + S q) + 72 <=? Z.of_N g) = true) by (apply Z.leb_le; exact Hg).
  rewrite E1, E2. reflexivity.
Qed.
