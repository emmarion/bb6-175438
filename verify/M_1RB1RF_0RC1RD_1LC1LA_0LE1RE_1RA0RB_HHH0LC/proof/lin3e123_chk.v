From L3 Require Import e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e17_to_e54_endl.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3e51_vbf lin3e93_sweep lin3e105_skel.
Import lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e51_vseg lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_powz q : p4 q = (2 ^ (2 * Z.of_nat q))%Z.
Proof. rewrite p4_eq. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Lemma pow4_lin j : (3 * Z.of_nat j + 1 <= 4 ^ Z.of_nat j)%Z.
Proof.
  induction j as [|j IH]; [vm_compute; discriminate|]. replace (Z.of_nat (S j)) with (Z.succ (Z.of_nat j)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma LpF_Z j : (6 * Z.of_N (lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof. pose proof (six_LZ j). lia. Qed.
Lemma bneed_Z p : (Z.of_N (bneed p) = 8 * Z.of_N (lin3e0_fastphi.LpF p) + 1 - 3 * Z.of_nat p)%Z.
Proof. unfold bneed. pose proof (LpF_Z p) as E. pose proof (pow4_lin p) as L. lia. Qed.
Lemma bneedV_Z p : 1 <= p -> (Z.of_N (bneedV p) = 8 * Z.of_N (lin3e0_fastphi.LpF (p - 1)) + 1 - 3 * Z.of_nat p)%Z.
Proof. intro H. unfold bneedV. pose proof (LpF_Z (p - 1)) as E. pose proof (pow4_lin (p - 1)) as L. lia. Qed.
Inductive kob := KA (ss0 : list seg) (g : N) | KB (p : nat) (g2 : N).
Definition toS (x : kob) : sobj := match x with KA ss0 g => OA (expand ss0) g | KB p g2 => OB p g2 end.
