From L3 Require Import e9_to_e16_pi d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e22_to_e57_ev e22_aend_to_aend.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e15_psi lin3e82_word.
Import lin3e82_word lin3s7_blk lin3e15_psi lin3e17_law lin3e22_fam lin3e22_aend.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import lin3d25_train.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition qKz (j : nat) : Z := ((2 * 4 ^ Z.of_nat (S (S j)) - 32 - 6 * Z.of_nat j) / 3)%Z.
Lemma qKz_eq j : Z.of_N (qK j) = qKz j.
Proof. unfold qKz. rewrite <- (qK_closed j), Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
(* value and count of a fresh register of M letters behind a train of q markers *)
Definition EvEF (M q : nat) (G : N) : Z := exitV q M (freshPrice M G).
Lemma EvEF_4 M q G : (EvEF M q G mod 4 = 0)%Z.
Proof. unfold EvEF, exitV. lia. Qed.
Definition cntE (M q : nat) (G : N) : Z := (2 + Z.of_N (cellsW (wFresh M)) + Z.of_N G + 4 + qKz (q - 1))%Z.
Definition arrivesF M q G g := freshE M q G g (M + q + 3)%nat (EvEF M q G) (cntE M q G).
Lemma arrives M q G g : crosses q M G -> arrivesF M q G g.
Proof.
  intros C. pose proof (fresh_cross q M G g C) as F. destruct C as (Q & _).
  rewrite !N2Z.inj_add, qKz_eq, !Z.add_assoc in F by lia. exact F.
Qed.
Definition aF (M q : nat) (G : N) : Z := (EvEF M q G + cntE M q G + 2 * Z.of_nat (M + q + 3) + 12)%Z.
Definition lifeF (M q : nat) (G : N) : Z :=
  (EvEF M q G + 2 * Z.of_nat (M + q + 3) + Z.of_N (lin3r20_round.gB (M + q + 3) 0))%Z.
Definition gF (M q : nat) (G g : N) : Z := (Z.of_N g - 4 - lifeF M q G - Z.of_nat (lin3m2_ahalf.cOv (M + q + 3)))%Z.
Definition ovfB (M q : nat) (G g : N) : bool := (lifeF M q G + Z.of_nat (lin3m2_ahalf.cOv (M + q + 3)) + 4 <=? Z.of_N g)%Z.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3b1_jump.LpN.
Theorem offOvf_ok M q G g : arrivesF M q G g -> ovfB M q G g = true ->
  OffOvf M (dts q) (M + q + 3) G g (aF M q G) (Z.to_nat (gF M q G g)).
Proof.
  unfold ovfB, lifeF. intros H HV. apply Z.leb_le in HV.
  replace (aF M q G) with (EvEF M q G + 2 * Z.of_nat (M + q + 3) + cntE M q G + 12)%Z by (unfold aF; lia).
  apply (fresh_ovf _ _ _ _ _ _ _ H). lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3b1_jump.LpN.
