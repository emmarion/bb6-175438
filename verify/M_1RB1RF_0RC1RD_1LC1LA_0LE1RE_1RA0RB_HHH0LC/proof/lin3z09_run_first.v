From L3 Require Import c1_to_e25_sim z04_to_z09_start z09_to_z09_at1330.
From BusyCoq Require Import Individual62.
From L3 Require lin3z04_num4 lin3z09_script4 lin3z09_half lin3z09_run_a lin3z09_run_b.
Import lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_script4 lin3z09_start lin3zh_engine lin3z09_same lin3z09_half lin3z09_parts lin3z09_run_a
 lin3z09_run_b.
From Coq Require Import List NArith.
Import ListNotations.
(* The first 2,588 moves of level 4's run end in the state half: from two parts. *)
Definition x4s : lscfg := x4Y d_P d_cnt d_cn d_s d_d d_g d_gd d_L [(S1, 6%N)]
  [TReg 63083 63082; TRun (S0, 30%N); TRun (S1, 6%N); TRun (S0, 6%N); TRun (S1, 3%N); TRun (S0, 1%N); TRun (S1, 6%N)].
Lemma first_half : stateb (runN (firstn 2588 sc4) x4s) half = true.
Proof.
  assert (E : firstn 2588 sc4 = firstn 1330 sc4 ++ firstn 1258 (skipn 1330 sc4)).
  { vm_compute. reflexivity. }
  unfold x4s. rewrite E, (runTo_ok _ (firstn 1258 (skipn 1330 sc4)) _ _ part_a). exact part_b.
Qed.
