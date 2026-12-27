(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c1_to_z09_fold c2_to_c9_glue c3_to_d28_climb
 c6_to_m1_ucert d40_to_r20_jumpc e16_to_e16_chk r13_to_r13_tlaw s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c1_cfast.
Import lin3t_round lin3b1_jump lin3m2_rcfg.
Fixpoint MdeathN2 (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [(3 + (3 * (2 * lin3e0_fastphi.LpF 1 - 2) + n))%N]
  | S (S p as q') => (3 + (3 * (2 * lin3e0_fastphi.LpF q - 2) + n))%N :: MdeathN2 q' 2
  end.
Lemma MdeathN2_eq q : forall n, MdeathN2 q n = MdeathN q n.
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN2 MdeathN]. rewrite lin3e0_fastphi.LpF_eq. reflexivity.
  - change (MdeathN2 (S (S p)) n) with ((3 + (3 * (2 * lin3e0_fastphi.LpF (S (S p)) - 2) + n))%N :: MdeathN2 (S p) 2).
    change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n))%N :: MdeathN (S p) 2).
    rewrite IH, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
End lin3c1_cfast.

Module lin3c4_cchild.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child lin3s5_child lin3c2_coll lin3d31_child
 lin3s7_cells lin3s7_child lin3s8_bor lin3c1_cfast2.
Definition fastOf8D (P : nat) (f : option fstate) (G : N) : option (N * fstate) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    match lin3c4_cdiv.fastStep8D P rho Dv b G with
    | Some (k1, rho2, D2) => Some (k1, ((4 * LP + 1)%N, xm, rho2, D2, pDp))
    | None => None
    end
  | None => None
  end.
Lemma fastOf8D_eq P f G : fastOf8D P f G = fastOf8 P f G.
Proof.
  unfold fastOf8D, fastOf8. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity].
  rewrite lin3c4_cdiv.fastStep8D_eq. reflexivity.
Qed.
Lemma blkW2_fast P rho : lin3e1b_fastphi2.blkW2 P rho = blkFast P rho.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Lemma phiENW2_phiEN P rho : lin3e1b_fastphi2.phiENW2 P rho = phiEN P rho.
Proof. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite blkW2_fast. reflexivity. Qed.
End lin3c4_cchild.
