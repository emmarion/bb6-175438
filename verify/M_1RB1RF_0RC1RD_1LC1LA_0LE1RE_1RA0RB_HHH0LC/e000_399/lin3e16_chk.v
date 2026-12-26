From L3 Require lin3d25_comp lin3d25_window lin3d27_death lin3m2_rcfg lin3s6_kd lin3s9_uo.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition U16c (P0 uf : nat) : Z := (lin3s9_uo.UoQ P0 + lin3s6_kd.KdC P0 + Z.of_nat uf)%Z.
Lemma U16c_eq P0 uf : U16c P0 uf = (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z.
Proof. unfold U16c. rewrite lin3s9_uo.UoQ_eq, lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. reflexivity. Qed.
